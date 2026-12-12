import graph.vertical.initial.source.row_pruning
import graph.vertical.initial.circle.slot_coordinates
import graph.core.physical_circle

/-!
# Trace

This module collects the following parts, each in its own section:

- `trace_connected`: The completed physical trace network is connected
- `trace_coordinates`: Literal completed physical trace slots
- `trace_incidence`: Completed trace incidence is literal original slot incidence
-/

/-! ## `trace_connected` -/

section

/-! # The completed physical trace network is connected

There is one physical row for each old row and each literal root. A source
circle joins its old incidences and root endpoint, while trace circle b joins
outer1 of root b to outer0 of its actual successor. These edges form one
connected network before any pattern-dependent pruning. No target matching
or component-cover premise occurs in the construction.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof

abbrev NetworkCircle {K : ℕ} (τ : Fin K → FramedShape) :=
  RootSkeleton.SourceCircleIndex τ ⊕ Fin K
abbrev NetworkVertex {K : ℕ} (τ : Fin K → FramedShape) :=
  RowOccurrence τ ⊕ NetworkCircle τ

inductive NetworkIncidence {K : ℕ} (τ : Fin K → FramedShape) :
    RowOccurrence τ → NetworkCircle τ → Prop
  | old (b : Fin K) (q : Fin (τ b).squares) (e : Fin ((τ b).interior+2))
      (h : (τ b).toShape.index q e≠0) :
      NetworkIncidence τ (Sum.inl ⟨b,q⟩) (Sum.inl ⟨b,e⟩)
  | rootLeft (b : Fin K) :
      NetworkIncidence τ (Sum.inr b) (Sum.inl ⟨b,(τ b).toShape.left⟩)
  | rootRight (b : Fin K) :
      NetworkIncidence τ (Sum.inr b) (Sum.inl ⟨b,(τ b).toShape.right⟩)
  | traceRight (b : Fin K) :
      NetworkIncidence τ (Sum.inr b) (Sum.inr b)
  | traceLeft (b : Fin K) :
      NetworkIncidence τ (Sum.inr (nextIndex b)) (Sum.inr b)

def NetworkAdjacent {K : ℕ} (τ : Fin K → FramedShape) :
    NetworkVertex τ → NetworkVertex τ → Prop
  | Sum.inl r,Sum.inr c => NetworkIncidence τ r c
  | Sum.inr c,Sum.inl r => NetworkIncidence τ r c
  | _,_ => False

theorem networkAdjacent_symm {K : ℕ} (τ : Fin K → FramedShape)
    {x y : NetworkVertex τ} (h : NetworkAdjacent τ x y) : NetworkAdjacent τ y x := by
  cases x <;> cases y <;> exact h

def networkSourceVertex {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    (τ b).toShape.Vertex → NetworkVertex τ
  | Sum.inl q => Sum.inl (Sum.inl ⟨b,q⟩)
  | Sum.inr e => Sum.inr (Sum.inl ⟨b,e⟩)

theorem networkSourceVertex_adjacent {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) {x y : (τ b).toShape.Vertex} (h : (τ b).toShape.Adjacent x y) :
    NetworkAdjacent τ (networkSourceVertex τ b x) (networkSourceVertex τ b y) := by
  cases x with
  | inl q =>
    cases y with
    | inl r => exact h.elim
    | inr e => exact NetworkIncidence.old b q e h
  | inr e =>
    cases y with
    | inl q => exact NetworkIncidence.old b q e h
    | inr f => exact h.elim

theorem networkSourceVertex_reach {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) {x y : (τ b).toShape.Vertex}
    (h : Relation.ReflTransGen (τ b).toShape.Adjacent x y) :
    Relation.ReflTransGen (NetworkAdjacent τ)
      (networkSourceVertex τ b x) (networkSourceVertex τ b y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (networkSourceVertex_adjacent τ b h)

theorem network_root_reaches_source {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K)
    (x : (τ b).toShape.Vertex) :
    Relation.ReflTransGen (NetworkAdjacent τ) (Sum.inl (Sum.inr b))
      (networkSourceVertex τ b x) := by
  exact (Relation.ReflTransGen.single (NetworkIncidence.rootLeft b)).trans
    (networkSourceVertex_reach τ b (horizontal_source_connected (hshape b) x))

theorem network_root_reaches_next {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    Relation.ReflTransGen (NetworkAdjacent τ) (Sum.inl (Sum.inr b))
      (Sum.inl (Sum.inr (nextIndex b))) := by
  have h1 : NetworkAdjacent τ (Sum.inl (Sum.inr b)) (Sum.inr (Sum.inr b)) :=
    NetworkIncidence.traceRight b
  have h2 : NetworkAdjacent τ (Sum.inr (Sum.inr b))
      (Sum.inl (Sum.inr (nextIndex b))) := NetworkIncidence.traceLeft b
  exact (Relation.ReflTransGen.single h1).tail h2

theorem network_root_zero_reaches_all {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (b : Fin K) :
    Relation.ReflTransGen (NetworkAdjacent τ)
      (Sum.inl (Sum.inr ⟨0,hK⟩)) (Sum.inl (Sum.inr b)) := by
  have haux (n : ℕ) (hn : n < K) :
      Relation.ReflTransGen (NetworkAdjacent τ)
        (Sum.inl (Sum.inr ⟨0,hK⟩)) (Sum.inl (Sum.inr ⟨n,hn⟩)) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have hn' : n < K := by omega
      have hnext : nextIndex (⟨n,hn'⟩ : Fin K)=⟨n+1,hn⟩ := by
        apply Fin.ext
        change (n+1)%K=n+1
        exact Nat.mod_eq_of_lt hn
      have hh := (ih hn').trans (network_root_reaches_next τ ⟨n,hn'⟩)
      simpa only [hnext] using hh
  exact haux b.val b.isLt

/-- Connectedness is derived from the actual proper horizontal source
geometry and the literal cyclic trace identifications. -/
theorem network_connected {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (x : NetworkVertex τ) :
    Relation.ReflTransGen (NetworkAdjacent τ) (Sum.inl (Sum.inr ⟨0,hK⟩)) x := by
  cases x with
  | inl r =>
    cases r with
    | inl a =>
      exact (network_root_zero_reaches_all τ hK a.1).trans
        (network_root_reaches_source τ hshape a.1 (Sum.inl a.2))
    | inr b => exact network_root_zero_reaches_all τ hK b
  | inr c =>
    cases c with
    | inl a =>
      exact (network_root_zero_reaches_all τ hK a.1).trans
        (network_root_reaches_source τ hshape a.1 (Sum.inr a.2))
    | inr b =>
      exact (network_root_zero_reaches_all τ hK b).tail (NetworkIncidence.traceRight b)

/-- Every component after an actual physical cut starts at the single
network root or touches the cut. This adds no target-slot address. -/
theorem network_component_has_anchor {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0 < K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (NetworkVertex τ)) (x : TraceCut.Retained D) :
    ∃ a : TraceCut.Retained D,
      (a.val=Sum.inl (Sum.inr ⟨0,hK⟩) ∨ ∃ d∈D,NetworkAdjacent τ d a.val) ∧
      Relation.ReflTransGen (TraceCut.retainedStep (NetworkAdjacent τ) D) a x :=
  TraceCut.exists_component_start D (Sum.inl (Sum.inr ⟨0,hK⟩))
    (network_connected τ hK hshape x.val) x.property

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `trace_coordinates` -/

section

/-! # Literal completed physical trace slots

Every old source row and original root row has four slots. Each physical
source circle has its two local slots; a trace circle has the outgoing
outer factor1 and its successor's incoming outer factor0. These are fixed
partitions of the original full-root slot set, before any Wick quotient.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

abbrev TraceCircleIndex {K : ℕ} (τ : Fin K → FramedShape) := SourceCircleIndex τ ⊕ Fin K

noncomputable def traceSuccessor (K : ℕ) : Fin K ≃ Fin K := CorePhysical.successorEquiv K

@[simp] theorem traceSuccessor_apply {K : ℕ} (b : Fin K) :
    traceSuccessor K b=nextIndex b := rfl

/-- Outgoing trace node b identifies outer1_b with outer0_(next b). -/
noncomputable def physicalCircle {K : ℕ} (τ : Fin K → FramedShape) :
    CircleOccurrence τ → TraceCircleIndex τ
  | ⟨b,Sum.inl e⟩ => Sum.inl ⟨b,e⟩
  | ⟨b,Sum.inr u⟩ => if u.val=0 then Sum.inr ((traceSuccessor K).symm b) else Sum.inr b

@[simp] theorem physicalCircle_source {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (e : Fin ((τ b).interior+2)) :
    physicalCircle τ (sourceCircle τ b e)=Sum.inl ⟨b,e⟩ := rfl

@[simp] theorem physicalCircle_outer_right {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    physicalCircle τ (outerCircle τ b 1)=Sum.inr b := rfl

@[simp] theorem physicalCircle_outer_left {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    physicalCircle τ (outerCircle τ b 0)=Sum.inr ((traceSuccessor K).symm b) := rfl

@[simp] theorem physicalCircle_outer_left_next {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    physicalCircle τ (outerCircle τ (nextIndex b) 0)=Sum.inr b := by
  change Sum.inr ((traceSuccessor K).symm (traceSuccessor K b))=Sum.inr b
  rw [Equiv.symm_apply_apply]

noncomputable def slotCircle {K : ℕ} (τ : Fin K → FramedShape) (z : FullSlots τ) :
    TraceCircleIndex τ := physicalCircle τ (factorCircle τ z.1)

def slotRow {K : ℕ} (τ : Fin K → FramedShape) (z : FullSlots τ) : RowOccurrence τ :=
  factorRow τ z.1

noncomputable def circleClass {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) :
    TraceCircleIndex τ → Quotient p.circle
  | Sum.inl ⟨b,e⟩ => Quotient.mk p.circle (sourceCircle τ b e)
  | Sum.inr b => Quotient.mk p.circle (outerCircle τ b 1)

theorem circleClass_physicalCircle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (z : CircleOccurrence τ) :
    circleClass p (physicalCircle τ z)=Quotient.mk p.circle z := by
  rcases z with ⟨b,z⟩
  cases z with
  | inl e => rfl
  | inr u =>
    fin_cases u
    · have hn : nextIndex ((traceSuccessor K).symm b)=b :=
        (traceSuccessor K).apply_symm_apply b
      have h := Quotient.sound (p.trace_boundary ((traceSuccessor K).symm b))
      change Quotient.mk p.circle (outerCircle τ ((traceSuccessor K).symm b) 1)=
        Quotient.mk p.circle (outerCircle τ b 0)
      simpa only [hn] using h
    · rfl

@[simp] theorem circleClass_slotCircle {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (z : FullSlots τ) :
    circleClass p (slotCircle τ z)=Quotient.mk p.circle (factorCircle τ z.1) :=
  circleClass_physicalCircle p _

def PhysicalCircleSlots {K : ℕ} (τ : Fin K → FramedShape) : TraceCircleIndex τ → Type
  | Sum.inl ⟨b,e⟩ => LocalSourceSlots (τ b) e
  | Sum.inr _ => Bool

noncomputable instance physicalCircleSlotsFintype {K : ℕ} (τ : Fin K → FramedShape)
    (c : TraceCircleIndex τ) : Fintype (PhysicalCircleSlots τ c) := by
  cases c with
  | inl c => rcases c with ⟨b,e⟩;exact inferInstanceAs (Fintype (LocalSourceSlots (τ b) e))
  | inr b => exact inferInstanceAs (Fintype Bool)

noncomputable def traceSlot {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) : Bool → FullSlots τ
  | false => outerFullSlot τ (b,1)
  | true => outerFullSlot τ (traceSuccessor K b,0)

noncomputable def physicalSlot {K : ℕ} (τ : Fin K → FramedShape) :
    (c : TraceCircleIndex τ) → PhysicalCircleSlots τ c → FullSlots τ
  | Sum.inl ⟨b,e⟩,x => localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x
  | Sum.inr b,x => traceSlot τ b x

@[simp] theorem slotCircle_traceSlot {K : ℕ} (τ : Fin K → FramedShape)
    (b : Fin K) (u : Bool) : slotCircle τ (traceSlot τ b u)=Sum.inr b := by
  cases u with
  | false =>
    unfold slotCircle traceSlot
    rw [show factorCircle τ (outerFullSlot τ (b,1)).1=outerCircle τ b 1 from
      physicalCircleSlot_outer_circle τ b 1,physicalCircle_outer_right]
  | true =>
    unfold slotCircle traceSlot
    rw [show factorCircle τ (outerFullSlot τ (traceSuccessor K b,0)).1=
      outerCircle τ (traceSuccessor K b) 0 from
      physicalCircleSlot_outer_circle τ _ 0,traceSuccessor_apply,physicalCircle_outer_left_next]

@[simp] theorem slotCircle_physicalSlot {K : ℕ} (τ : Fin K → FramedShape)
    (c : TraceCircleIndex τ) (x : PhysicalCircleSlots τ c) :
    slotCircle τ (physicalSlot τ c x)=c := by
  cases c with
  | inl c =>
    rcases c with ⟨b,e⟩
    change LocalSourceSlots (τ b) e at x
    change physicalCircle τ (factorCircle τ
      (localSourceSlot τ (fun _ => 0) b (Or.inl rfl) e x).1)=Sum.inl ⟨b,e⟩
    rw [localSourceSlot_circle,physicalCircle_source]
  | inr b => exact slotCircle_traceSlot τ b x

theorem traceSlot_injective {K : ℕ} (τ : Fin K → FramedShape) (b : Fin K) :
    Function.Injective (traceSlot τ b) := by
  intro x y h
  cases x <;> cases y
  · rfl
  · have hf := congrArg (fun z : FullSlots τ =>
      match z.1.2 with | Sum.inl _ => (none : Option (Fin 4)) | Sum.inr u => some u) h
    change some (outerRootIndex 1)=some (outerRootIndex 0) at hf
    have hh := congrArg Fin.val (Option.some.inj hf)
    norm_num [outerRootIndex] at hh
  · have hf := congrArg (fun z : FullSlots τ =>
      match z.1.2 with | Sum.inl _ => (none : Option (Fin 4)) | Sum.inr u => some u) h
    change some (outerRootIndex 0)=some (outerRootIndex 1) at hf
    have hh := congrArg Fin.val (Option.some.inj hf)
    norm_num [outerRootIndex] at hh
  · rfl

theorem physicalSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (c : TraceCircleIndex τ) : Function.Injective (physicalSlot τ c) := by
  cases c with
  | inl c => exact localSourceSlot_injective τ (fun _ => 0) c.1 (Or.inl rfl) c.2
  | inr b => exact traceSlot_injective τ b

theorem totalPhysicalSlot_bijective {K : ℕ} (τ : Fin K → FramedShape) :
    Function.Bijective (fun z : Σ c,PhysicalCircleSlots τ c => physicalSlot τ z.1 z.2) := by
  constructor
  · rintro ⟨c,x⟩ ⟨d,y⟩ h
    have hcd : c=d := by
      have hh := congrArg (slotCircle τ) h
      simpa only [slotCircle_physicalSlot] using hh
    subst d
    have hxy : x=y := physicalSlot_injective τ c h
    apply Sigma.ext (show c=c from rfl)
    exact heq_of_eq hxy
  · intro z
    obtain ⟨a,rfl⟩ := (physicalCircleSlotEquiv τ).surjective z
    cases a with
    | inl r =>
      rcases r with ⟨b,u⟩
      fin_cases u
      · refine ⟨⟨Sum.inr ((traceSuccessor K).symm b),true⟩,?_⟩
        change outerFullSlot τ (traceSuccessor K ((traceSuccessor K).symm b),0)=outerFullSlot τ (b,0)
        rw [Equiv.apply_symm_apply]
      · exact ⟨⟨Sum.inr b,false⟩,rfl⟩
    | inr a =>
      rcases a with ⟨⟨b,e⟩,x⟩
      exact ⟨⟨Sum.inl ⟨b,e⟩,x⟩,rfl⟩

noncomputable def fullPhysicalSlotEquiv {K : ℕ} (τ : Fin K → FramedShape) :
    (Σ c,PhysicalCircleSlots τ c) ≃ FullSlots τ :=
  Equiv.ofBijective _ (totalPhysicalSlot_bijective τ)

theorem physicalCircleSlots_card {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    Fintype.card (PhysicalCircleSlots τ c)=2 := by
  cases c with
  | inl c => exact localSourceSlots_card (τ c.1) c.2 (hshape c.1)
  | inr b => exact Fintype.card_bool

noncomputable def physicalCircleFiberEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (c : TraceCircleIndex τ) : PhysicalCircleSlots τ c ≃ {z : FullSlots τ // slotCircle τ z=c} :=
  Equiv.ofBijective (fun x => ⟨physicalSlot τ c x,slotCircle_physicalSlot τ c x⟩) (by
    constructor
    · intro x y h
      exact physicalSlot_injective τ c (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨⟨d,x⟩,rfl⟩ := (fullPhysicalSlotEquiv τ).surjective z
      have hd : d=c := (slotCircle_physicalSlot τ d x).symm.trans hz
      subst d
      exact ⟨x,rfl⟩)

theorem actual_circle_fiber_card {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) :
    Nat.card {z : FullSlots τ // slotCircle τ z=c}=2 := by
  rw [←Nat.card_congr (physicalCircleFiberEquiv τ c),Nat.card_eq_fintype_card]
  exact physicalCircleSlots_card τ hshape c

/-- Literal old and root row fibers; roots retain the original factor index. -/
def PhysicalRowSlots {K : ℕ} (τ : Fin K → FramedShape) : RowOccurrence τ → Type
  | Sum.inl ⟨b,q⟩ => VerticalRootPairGramWick.SourceRowSlots (τ b) q
  | Sum.inr _ => Fin 4

noncomputable instance physicalRowSlotsFintype {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) : Fintype (PhysicalRowSlots τ a) := by
  cases a with
  | inl a => rcases a with ⟨b,q⟩;exact inferInstanceAs (Fintype (VerticalRootPairGramWick.SourceRowSlots (τ b) q))
  | inr b => exact inferInstanceAs (Fintype (Fin 4))

def physicalRowSlot {K : ℕ} (τ : Fin K → FramedShape) :
    (a : RowOccurrence τ) → PhysicalRowSlots τ a → FullSlots τ
  | Sum.inl ⟨b,q⟩,x => sourceRowSlot τ (fun _ => 0) b q x
  | Sum.inr b,u => fullRootSlot τ b u

@[simp] theorem slotRow_physicalRowSlot {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) (x : PhysicalRowSlots τ a) :
    slotRow τ (physicalRowSlot τ a x)=a := by
  cases a <;> rfl

theorem physicalRowSlots_card {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) :
    Fintype.card (PhysicalRowSlots τ a)=4 := by
  cases a with
  | inl a => exact sourceRowSlots_card (τ a.1) (hshape a.1) a.2
  | inr b => exact Fintype.card_fin 4

theorem physicalRowSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) : Function.Injective (physicalRowSlot τ a) := by
  cases a with
  | inl a => exact sourceRowSlot_injective τ (fun _ => 0) a.1 a.2
  | inr b =>
    intro u v h
    have hf := congrArg Sigma.fst h
    exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj hf).2)

theorem physicalRowSlot_fiber_surjective {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) (z : FullSlots τ) (hz : slotRow τ z=a) :
    ∃ x : PhysicalRowSlots τ a,physicalRowSlot τ a x=z := by
  cases a with
  | inl a =>
    obtain ⟨x,hx⟩ := slot_eq_sourceRowSlot_of_factorRow_eq τ (fun _ => 0) a z hz
    exact ⟨x,hx.symm⟩
  | inr b =>
    rcases z with ⟨⟨c,f⟩,r⟩
    cases f with
    | inl y => cases hz
    | inr u =>
      have hcb : c=b := Sum.inr.inj hz
      subst c
      refine ⟨u,?_⟩
      exact (rootSlot_ordinal_zero τ (fun _ => 0) b (Or.inl rfl) u r).symm

noncomputable def physicalRowFiberEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) : PhysicalRowSlots τ a ≃ {z : FullSlots τ // slotRow τ z=a} :=
  Equiv.ofBijective (fun x => ⟨physicalRowSlot τ a x,slotRow_physicalRowSlot τ a x⟩) (by
    constructor
    · intro x y h
      exact physicalRowSlot_injective τ a (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨x,hx⟩ := physicalRowSlot_fiber_surjective τ a z hz
      exact ⟨x,Subtype.ext hx⟩)

theorem actual_row_fiber_card {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : RowOccurrence τ) :
    Nat.card {z : FullSlots τ // slotRow τ z=a}=4 := by
  rw [←Nat.card_congr (physicalRowFiberEquiv τ a),Nat.card_eq_fintype_card]
  exact physicalRowSlots_card τ hshape a

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `trace_incidence` -/

section

/-! # Completed trace incidence is literal original slot incidence

The connected physical network has no surrogate edges: every incidence
has an actual full-root Fourier slot, and every original slot gives one
of its listed physical row/circle incidences.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof
open RootSkeleton

theorem networkIncidence_exists_slot {K : ℕ} (τ : Fin K → FramedShape)
    {a : RowOccurrence τ} {c : NetworkCircle τ} (h : NetworkIncidence τ a c) :
    ∃ z : FullSlots τ,slotRow τ z=a ∧ slotCircle τ z=c := by
  cases h with
  | old b q e he =>
    let x : VerticalRootPairGramWick.SourceRowSlots (τ b) q := ⟨e,⟨0,by
      change 0 < (τ b).toShape.index q e
      exact Nat.pos_of_ne_zero he⟩⟩
    exact ⟨sourceRowSlot τ (fun _ => 0) b q x,rfl,rfl⟩
  | rootLeft b => exact ⟨fullRootSlot τ b 2,rfl,rfl⟩
  | rootRight b => exact ⟨fullRootSlot τ b 3,rfl,rfl⟩
  | traceRight b => exact ⟨outerFullSlot τ (b,1),rfl,rfl⟩
  | traceLeft b =>
    refine ⟨outerFullSlot τ (nextIndex b,0),rfl,?_⟩
    exact physicalCircle_outer_left_next τ b

theorem networkIncidence_actual_slot {K : ℕ} (τ : Fin K → FramedShape)
    (z : FullSlots τ) : NetworkIncidence τ (slotRow τ z) (slotCircle τ z) := by
  rcases z with ⟨⟨b,f⟩,r⟩
  cases f with
  | inl x =>
    rcases x with ⟨q,e⟩
    apply NetworkIncidence.old b q e
    have hr := r.isLt
    change r.val < (τ b).toShape.index q e at hr
    omega
  | inr u =>
    fin_cases u
    · change NetworkIncidence τ (Sum.inr b) (Sum.inr ((traceSuccessor K).symm b))
      have hn : nextIndex ((traceSuccessor K).symm b)=b :=
        (traceSuccessor K).apply_symm_apply b
      simpa only [hn] using
        (NetworkIncidence.traceLeft (τ := τ) ((traceSuccessor K).symm b))
    · exact NetworkIncidence.traceRight b
    · exact NetworkIncidence.rootLeft b
    · exact NetworkIncidence.rootRight b

/-- Exact interface from the connected physical network to the original
mate permutation and its actual slot fibers. -/
theorem network_incidence_iff_exists_actual_slot {K : ℕ} (τ : Fin K → FramedShape)
    (a : RowOccurrence τ) (c : TraceCircleIndex τ) :
    NetworkIncidence τ a c ↔ ∃ z : FullSlots τ,slotRow τ z=a ∧ slotCircle τ z=c := by
  constructor
  · exact networkIncidence_exists_slot τ
  · rintro ⟨z,ha,hc⟩
    have h := networkIncidence_actual_slot τ z
    rw [ha,hc] at h
    exact h

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
