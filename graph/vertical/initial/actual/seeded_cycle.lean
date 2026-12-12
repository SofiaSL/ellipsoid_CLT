import graph.vertical.initial.seeded.cycle_writer
import graph.vertical.initial.mate_cycle_cost
import graph.vertical.initial.seeded.cycle

/-!
# Seeded cycle

This module collects the following parts, each in its own section:

- `flat_ports`: Actual full ports are the generic two-port cycle alphabet
- `seeded_cycle`: A concrete seeded cycle for the actual original full-root mate
-/

/-! ## `flat_ports` -/

section

/-! # Actual full ports are the generic two-port cycle alphabet

The fixed physical circle partition and its actual two-slot fibers give a
literal reindexing of all original full-root ports. Actual raw mate edges
become exactly the generic flat matching edges. Their physical components
and the generic alternating cycle lengths therefore agree exactly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def physicalCircleSlotsEquivFlat {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    (Σ c,PhysicalCircleSlots τ c) ≃ TraceCircleIndex τ × Bool where
  toFun z := (z.1,physicalCircleBoolCoordinates τ hshape z.1 z.2)
  invFun z := ⟨z.1,(physicalCircleBoolCoordinates τ hshape z.1).symm z.2⟩
  left_inv z := by rcases z with ⟨c,u⟩;simp only [Equiv.symm_apply_apply]
  right_inv z := by rcases z with ⟨c,u⟩;simp only [Equiv.apply_symm_apply]

/-- The original fixed physical partition, with two Boolean ports per node. -/
noncomputable def fullFlatPortEquiv {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    FullSlots τ ≃ TraceCircleIndex τ × Bool :=
  (fullPhysicalSlotEquiv τ).symm.trans (physicalCircleSlotsEquivFlat τ hshape)

@[simp] theorem fullFlatPortEquiv_physicalSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ)
    (u : PhysicalCircleSlots τ c) :
    fullFlatPortEquiv τ hshape (physicalSlot τ c u)=
      (c,physicalCircleBoolCoordinates τ hshape c u) := by
  change physicalCircleSlotsEquivFlat τ hshape
    ((fullPhysicalSlotEquiv τ).symm ((fullPhysicalSlotEquiv τ) ⟨c,u⟩))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem fullFlatPortEquiv_symm_apply {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (c : TraceCircleIndex τ) (u : Bool) :
    (fullFlatPortEquiv τ hshape).symm (c,u)=
      physicalSlot τ c ((physicalCircleBoolCoordinates τ hshape c).symm u) := rfl

@[simp] theorem fullFlatPortEquiv_fst {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    (fullFlatPortEquiv τ hshape z).1=slotCircle τ z := by
  obtain ⟨⟨c,u⟩,rfl⟩ := (fullPhysicalSlotEquiv τ).surjective z
  change (fullFlatPortEquiv τ hshape (physicalSlot τ c u)).1=
    slotCircle τ (physicalSlot τ c u)
  rw [fullFlatPortEquiv_physicalSlot,slotCircle_physicalSlot]

/-- The original other port at the SAME physical circle, independent of
any Wick pairing or rooted quotient class. -/
noncomputable def physicalOtherPort {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) : Equiv.Perm (FullSlots τ) :=
  ((fullFlatPortEquiv τ hshape).trans AlternatingCycle.flipPort).trans
    (fullFlatPortEquiv τ hshape).symm

@[simp] theorem fullFlatPortEquiv_physicalOtherPort {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (z : FullSlots τ) :
    fullFlatPortEquiv τ hshape (physicalOtherPort τ hshape z)=
      AlternatingCycle.flipPort (fullFlatPortEquiv τ hshape z) := by
  change fullFlatPortEquiv τ hshape ((fullFlatPortEquiv τ hshape).symm
    (AlternatingCycle.flipPort (fullFlatPortEquiv τ hshape z)))=_
  rw [Equiv.apply_symm_apply]

@[simp] theorem physicalOtherPort_circle {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    slotCircle τ (physicalOtherPort τ hshape z)=slotCircle τ z := by
  rw [←fullFlatPortEquiv_fst τ hshape,fullFlatPortEquiv_physicalOtherPort,
    AlternatingCycle.flipPort_fst,fullFlatPortEquiv_fst]

@[simp] theorem physicalOtherPort_physicalOtherPort {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (z : FullSlots τ) : physicalOtherPort τ hshape (physicalOtherPort τ hshape z)=z := by
  apply (fullFlatPortEquiv τ hshape).injective
  rw [fullFlatPortEquiv_physicalOtherPort,fullFlatPortEquiv_physicalOtherPort,
    AlternatingCycle.flipPort_flipPort]

theorem physicalOtherPort_ne {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (z : FullSlots τ) :
    physicalOtherPort τ hshape z≠z := by
  intro h
  have hh := congrArg (fullFlatPortEquiv τ hshape) h
  rw [fullFlatPortEquiv_physicalOtherPort] at hh
  exact AlternatingCycle.flipPort_ne _ hh

/-- The ACTUAL original raw mate, with colors forgotten only after its
literal full-slot reindexing. -/
noncomputable def flatPhysicalPairing {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0)) :
    PlainMatching (TraceCircleIndex τ × Bool) :=
  plainMatchingEquiv (fullFlatPortEquiv τ hshape) (forgetColors W)

@[simp] theorem flatPhysicalPairing_mate {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0))
    (z : FullSlots τ) :
    (flatPhysicalPairing τ hshape W).val (fullFlatPortEquiv τ hshape z)=
      fullFlatPortEquiv τ hshape (W.val z) :=
  plainMatchingEquiv_apply (fullFlatPortEquiv τ hshape) (forgetColors W) z

/-- Generic flat mate adjacency and the actual original physical mate-only
relation have exactly the same generators up to edge orientation. -/
theorem flatPhysicalPairing_mateNodeSetoid {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (W : RawPairing τ (fun _ => 0)) :
    AlternatingCycle.mateNodeSetoid (flatPhysicalPairing τ hshape W)=mateCircleSetoid W := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    obtain ⟨u,hu⟩ := h
    obtain ⟨z,hz⟩ := (fullFlatPortEquiv τ hshape).surjective (a,u)
    have hstart : slotCircle τ z=a :=
      (fullFlatPortEquiv_fst τ hshape z).symm.trans (congrArg Prod.fst hz)
    have hm := congrArg Prod.fst (flatPhysicalPairing_mate τ hshape W z)
    rw [hz] at hm
    have hend : slotCircle τ (W.val z)=b :=
      (fullFlatPortEquiv_fst τ hshape (W.val z)).symm.trans (hm.symm.trans hu)
    have hh : (mateCircleSetoid W).r (slotCircle τ (W.val z)) (slotCircle τ z) :=
      mateCircleSetoid_mate W z
    rw [hstart,hend] at hh
    exact (mateCircleSetoid W).symm hh
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate z =>
      have hz : (slotCircle τ z,(fullFlatPortEquiv τ hshape z).2)=
          fullFlatPortEquiv τ hshape z :=
        Prod.ext (fullFlatPortEquiv_fst τ hshape z).symm rfl
      have he : AlternatingCycle.MateNodeStep (flatPhysicalPairing τ hshape W)
          (slotCircle τ z) (slotCircle τ (W.val z)) := by
        refine ⟨(fullFlatPortEquiv τ hshape z).2,?_⟩
        rw [hz,flatPhysicalPairing_mate,fullFlatPortEquiv_fst]
      exact (AlternatingCycle.mateNodeSetoid (flatPhysicalPairing τ hshape W)).symm
        (Relation.EqvGen.rel _ _ he)

/-- Generic alternating length is the actual physical mate-component size. -/
theorem flatPhysicalPairing_cycleLength_eq_related_card {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (z : FullSlots τ) :
    AlternatingCycle.cycleLength (flatPhysicalPairing τ hshape W)
        (fullFlatPortEquiv τ hshape z)=
      Nat.card {c : TraceCircleIndex τ // (mateCircleSetoid W).r (slotCircle τ z) c} := by
  rw [AlternatingCycle.cycleLength_eq_component_card,
    flatPhysicalPairing_mateNodeSetoid,fullFlatPortEquiv_fst]

/-- The same length is the exact cardinal of parser's actual support set. -/
theorem flatPhysicalPairing_cycleLength_eq_support_card {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (W : RawPairing τ (fun _ => 0)) (z : FullSlots τ) :
    AlternatingCycle.cycleLength (flatPhysicalPairing τ hshape W)
        (fullFlatPortEquiv τ hshape z)=
      (mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z))).card := by
  rw [flatPhysicalPairing_cycleLength_eq_related_card]
  have hp (c : TraceCircleIndex τ) :
      (mateCircleSetoid W).r (slotCircle τ z) c ↔
        c∈mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z)) := by
    simp only [mateCircleSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact Quotient.sound ((mateCircleSetoid W).symm h)
    · intro h
      exact (mateCircleSetoid W).symm (Quotient.exact h)
  let e : {c : TraceCircleIndex τ // (mateCircleSetoid W).r (slotCircle τ z) c} ≃
      ↥(mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z))) :=
    Equiv.subtypeEquiv (Equiv.refl _) hp
  have h := Nat.card_congr e
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `seeded_cycle` -/

section

/-! # A concrete seeded cycle for the actual original full-root mate

The seed is an original literal slot and the target tape uses its fixed
physical flat reindexing. Actual mate-component cardinality supplies the
c-2 bound. Equal seed mates and equal reconstructed records recover the
original raw pairing on every slot of this entire mate component.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton
open AlternatingCycle CycleWalk

variable {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))

noncomputable def actualWriteSeededCycle (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) : Option (Record (TraceCircleIndex τ×Bool)) :=
  writeSeededCycle (flatPhysicalPairing τ hshape W) known (fullFlatPortEquiv τ hshape z)

/-- The actual finite writer succeeds; its target cost uses the ORIGINAL
mate-only physical component, rather than an assumed class-size oracle. -/
theorem actualWriteSeededCycle_exists (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) :
    ∃ r : Record (TraceCircleIndex τ×Bool),
      actualWriteSeededCycle τ hshape W known z=some r ∧
      r.edges.length=
        (mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z))).card-1 ∧
      r.targets.length≤
        (mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z))).card-2 := by
  obtain ⟨r,hw,he,ht⟩ := writeSeededCycle_exists (flatPhysicalPairing τ hshape W)
    known (fullFlatPortEquiv τ hshape z)
  rw [flatPhysicalPairing_cycleLength_eq_support_card] at he ht
  exact ⟨r,hw,he,ht⟩

theorem actualWriteSeededCycle_target_length_le (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r) :
    r.targets.length≤
      (mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z))).card-2 := by
  have h := writeSeededCycle_target_length_le (flatPhysicalPairing τ hshape W)
    known (fullFlatPortEquiv τ hshape z) r hw
  simpa only [flatPhysicalPairing_cycleLength_eq_support_card] using h

/-- Returning to original coordinates gives genuine original raw mates
for every reconstructed edge. -/
theorem actualWriteSeededCycle_edges_actual (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r)
    (e : (TraceCircleIndex τ×Bool)×(TraceCircleIndex τ×Bool)) (he : e∈r.edges) :
    W.val ((fullFlatPortEquiv τ hshape).symm e.1)=
      (fullFlatPortEquiv τ hshape).symm e.2 := by
  apply (fullFlatPortEquiv τ hshape).injective
  rw [Equiv.apply_symm_apply]
  have hm := flatPhysicalPairing_mate τ hshape W ((fullFlatPortEquiv τ hshape).symm e.1)
  rw [Equiv.apply_symm_apply] at hm
  have hf := writeSeededCycle_edges_actual (flatPhysicalPairing τ hshape W) known
    (fullFlatPortEquiv τ hshape z) r hw e he
  exact hm.symm.trans hf.symm

/-- Seed and output edges cover both original ports over every node of
this actual mate-only component. -/
theorem actualSeededEdges_cover_component (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r)
    (y : FullSlots τ) (hy : (mateCircleSetoid W).r (slotCircle τ z) (slotCircle τ y)) :
    ∃ e∈seededEdges (flatPhysicalPairing τ hshape W) (fullFlatPortEquiv τ hshape z) r,
      e.1=fullFlatPortEquiv τ hshape y ∨ e.2=fullFlatPortEquiv τ hshape y := by
  apply seededEdges_cover_component (flatPhysicalPairing τ hshape W) known
    (fullFlatPortEquiv τ hshape z) r hw (fullFlatPortEquiv τ hshape y)
  rw [flatPhysicalPairing_mateNodeSetoid]
  simpa only [fullFlatPortEquiv_fst] using hy

/-- Across different actual raw pairings, a shared original seed mate and
shared reader edge output determine every original mate in this component.
No component decoder, all0 marking or target count is assumed. -/
theorem actualWriteSeededCycle_same_edges_determine_component
    (W V : RawPairing τ (fun _ => 0))
    (knownW knownV : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r s : Record (TraceCircleIndex τ×Bool))
    (hW : actualWriteSeededCycle τ hshape W knownW z=some r)
    (hV : actualWriteSeededCycle τ hshape V knownV z=some s)
    (hseed : W.val z=V.val z) (hedges : r.edges=s.edges)
    (y : FullSlots τ) (hy : (mateCircleSetoid W).r (slotCircle τ z) (slotCircle τ y)) :
    V.val y=W.val y := by
  apply (fullFlatPortEquiv τ hshape).injective
  rw [←flatPhysicalPairing_mate τ hshape V,←flatPhysicalPairing_mate τ hshape W]
  apply writeSeededCycle_same_edges_determine_component
    (flatPhysicalPairing τ hshape W) (flatPhysicalPairing τ hshape V)
    knownW knownV (fullFlatPortEquiv τ hshape z) r s hW hV
  · simpa only [flatPhysicalPairing_mate] using congrArg (fullFlatPortEquiv τ hshape) hseed
  · exact hedges
  · rw [flatPhysicalPairing_mateNodeSetoid]
    simpa only [fullFlatPortEquiv_fst] using hy

/-- The physical input nodes of this actual record are queried at most
once, even though the reader uses the full common physical-node fuel. -/
theorem actualWriteSeededCycle_physical_queries_injective
    (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r) :
    Function.Injective (fun i : Fin r.edges.length => (r.edges[i.val]'i.isLt).1.1) :=
  writeWalk_physical_queries_injective (flatPhysicalPairing τ hshape W) known
    (fullFlatPortEquiv τ hshape z) (Fintype.card (TraceCircleIndex τ))
    (step (flatPhysicalPairing τ hshape W) (fullFlatPortEquiv τ hshape z)) r hw

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
