import graph.rooted.transport_encoder
import graph.component.exploration
import graph.regular.component_partition
import graph.overlap.wick_witness

/-!
# Mate transport

This module collects the following parts, each in its own section:

- `component_encoding`: Supplying the transport encoder from actual regular components
- `mate_transport`: Actual Wick mates are the unrestricted regular-row transports
-/

/-! ## `component_encoding` -/

section

/-!
# Supplying the transport encoder from actual regular components

Every component rooted at a square has an actual source-only decreasing-rank
exploration and a covered retained circle at each exploration edge. The
entering source slots are fixed before any target map is selected. These facts
supply the hypotheses of the explicit rooted transport injection.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

/-- A retained circle in a component rooted at a square has an actual retained
square neighbor. Isolated-circle components are thereby excluded exactly. -/
theorem regular_component_circle_covered {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares)
    (ha : (.inl a : (τ i).Vertex) ∉ regularDeleted p i) :
    let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
    ∀ c : TraceTransport.CircleDomain (τ i) (componentDeleted p i root),
      ∃ b : RegularComponentSquare p i root, (τ i).index b.val c.val ≠ 0 := by
  let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
  change ∀ c : TraceTransport.CircleDomain (τ i) (componentDeleted p i root),
    ∃ b : RegularComponentSquare p i root, (τ i).index b.val c.val ≠ 0
  intro c
  obtain ⟨hc, hpath⟩ := (not_mem_componentDeleted_iff p i root (.inr c.val)).mp c.property
  rcases hpath.cases_tail with heq | ⟨v, hprefix, hstep⟩
  · have heq' : (.inr c.val : (τ i).Vertex) = .inl a := congrArg Subtype.val heq
    cases heq'
  · rcases v with ⟨v, hv⟩
    cases v with
    | inl b =>
      have hb : (.inl b : (τ i).Vertex) ∉ componentDeleted p i root :=
        (not_mem_componentDeleted_iff p i root (.inl b)).mpr ⟨hv, hprefix⟩
      exact ⟨⟨b, hb⟩, hstep⟩
    | inr d => exact hstep.elim

/-- The source-only entering slots and ranks required by the actual encoder
exist for every retained component containing a square. -/
theorem regular_component_encoder_geometry {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares)
    (ha : (.inl a : (τ i).Vertex) ∉ regularDeleted p i)
    (src : ∀ b : RegularComponentSquare p i ⟨.inl a, ha⟩,
      (τ i).RowSlot b.val ≃ FourSlot.Slot) :
    let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
    let a0 : RegularComponentSquare p i root := ⟨a, root_not_mem_componentDeleted p i root⟩
    ∃ (enter : ∀ b : RegularComponentSquare p i root, (τ i).RowSlot b.val)
      (rank : RegularComponentSquare p i root → ℕ),
      (∀ b, b ≠ a0 → ∃ q, rank q < rank b ∧
        ∃ c : TraceTransport.CircleDomain (τ i) (componentDeleted p i root),
          (τ i).index q.val c.val ≠ 0 ∧ (enter b).1 = c.val) ∧
      (∀ c : TraceTransport.CircleDomain (τ i) (componentDeleted p i root),
        ∃ b : RegularComponentSquare p i root, (τ i).index b.val c.val ≠ 0) := by
  classical
  let root : TraceCut.Retained (regularDeleted p i) := ⟨.inl a, ha⟩
  let a0 : RegularComponentSquare p i root := ⟨a, root_not_mem_componentDeleted p i root⟩
  obtain ⟨rank, _, hparent⟩ := regular_component_source_rank p i a ha
  have hex (b : RegularComponentSquare p i root) (hb : b ≠ a0) :
      ∃ q, rank q < rank b ∧
        ∃ c : TraceTransport.CircleDomain (τ i) (componentDeleted p i root),
          (τ i).index q.val c.val ≠ 0 ∧ (τ i).index b.val c.val ≠ 0 := by
    obtain ⟨q, hq, _, c, hc, hqc, hbc⟩ := hparent b hb
    have hqcomp := (not_mem_componentDeleted_iff p i root (.inl q.val)).mp q.property
    have hccomp : (.inr c : (τ i).Vertex) ∉ componentDeleted p i root :=
      (not_mem_componentDeleted_iff p i root (.inr c)).mpr (hqcomp.tail hc hqc)
    exact ⟨q, hq, ⟨c, hccomp⟩, hqc, hbc⟩
  let parent (b : RegularComponentSquare p i root) (hb : b ≠ a0) := (hex b hb).choose
  let circle (b : RegularComponentSquare p i root) (hb : b ≠ a0) :=
    (hex b hb).choose_spec.2.choose
  let enter (b : RegularComponentSquare p i root) : (τ i).RowSlot b.val :=
    if hb : b = a0 then hb.symm ▸ (src a0).symm (false, false)
    else ⟨(circle b hb).val, ⟨0, Nat.pos_of_ne_zero (hex b hb).choose_spec.2.choose_spec.2⟩⟩
  refine ⟨enter, rank, ?_, regular_component_circle_covered p i a ha⟩
  intro b hb
  refine ⟨parent b hb, (hex b hb).choose_spec.1, circle b hb,
    (hex b hb).choose_spec.2.choose_spec.1, ?_⟩
  dsimp only [enter]
  rw [dite_eq_right hb]

/-- Actual regular components supply all source geometry for the closed
rooted transport count. Pair coordinates and the good-root set are fixed
source/target data; no transport decoder is hypothesized. -/
theorem regular_component_transport_card_le {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (a : Fin (τ i).squares)
    (ha : (.inl a : (τ i).Vertex) ∉ regularDeleted p i) (σ : BipartiteShape)
    (src : ∀ b : RegularComponentSquare p i ⟨.inl a, ha⟩,
      (τ i).RowSlot b.val ≃ FourSlot.Slot)
    (dst : ∀ b : Fin σ.squares, σ.RowSlot b ≃ FourSlot.Slot)
    (good : RegularComponentSquare p i ⟨.inl a, ha⟩ → Prop)
    (hcol : ∀ c, (∑ b, σ.index b c) ≤ 2) :
    Nat.card (TraceTransport.Transport (τ i) σ (componentDeleted p i ⟨.inl a, ha⟩) src dst good) ≤
      Nat.card (TraceTransport.TargetSlot σ) *
        ∏ b : RegularComponentSquare p i ⟨.inl a, ha⟩, (if good b then 2 else 6) := by
  obtain ⟨enter, rank, hpredecessor, hcover⟩ := regular_component_encoder_geometry p i a ha src
  exact TraceTransport.Transport.card_le _ enter rank hpredecessor hcover hcol

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `mate_transport` -/

section

/-!
# Actual Wick mates are the unrestricted regular-row transports

The coordinate-fiber construction of `regularSquareWickEquiv` retains the
actual involution, including permutations of repeated Hermite slots. This
module identifies its pointwise output with the physical global slot mate.
Thus a local star transport encodes that Wick choice itself.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- A full Fourier row slot viewed as an original slot occurrence. -/
def rowSlotOccurrence {k : ℕ} {τ : Fin k → BipartiteShape}
    (i : Fin k) (b : Fin (τ i).squares) (a : (τ i).RowSlot b) :
    FourierSlotOccurrence τ :=
  ⟨⟨i, b, a.1⟩, a.2⟩

private noncomputable def rowCircleCoordinateEquivAt
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (j : Fin k) (b' : Fin (τ j).squares) (C : Quotient p.circle)
    (s : Quotient p.square) (hs : Quotient.mk p.square ⟨j, b'⟩ = s) :
    RowCircleFiber p j b' C ≃ CoordinateBlockFiber p s C j := by
  simpa only [hs] using rowCircleCoordinateEquiv p j b' C

/-- Changing the square-class tag changes no physical incidence or slot. -/
private theorem rowCircleCoordinateEquivAt_physical
    {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ)
    (j : Fin k) (b' : Fin (τ j).squares) (C : Quotient p.circle)
    (s : Quotient p.square) (hs : Quotient.mk p.square ⟨j, b'⟩ = s)
    (x : RowCircleFiber p j b' C) :
    actualCoordinateSlotEquiv p
      ⟨(s, C), (rowCircleCoordinateEquivAt p j b' C s hs x).val⟩ =
        rowSlotOccurrence j b' x.val := by
  subst s
  rfl

private theorem regularCoordinatePairingEquiv_physical
    {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) (C : Quotient p.circle)
    (u : Wick.Pairing
      (fun a : CoordinateSlots p (Quotient.mk p.square ⟨i, b⟩) C => a.1))
    (x : RowCircleFiber p i b C) :
    actualCoordinateSlotEquiv p
      ⟨(Quotient.mk p.square ⟨i, b⟩, C),
        u.val (rowCircleCoordinateEquiv p i b C x).val⟩ =
      rowSlotOccurrence j b'
        (regularCoordinatePairingEquiv p i j hij b b' hs honly C u x).val := by
  let s := Quotient.mk p.square ⟨i, b⟩
  let R := rowCircleCoordinateEquivAt p j b' C s hs
  have hz :
      (R (regularCoordinatePairingEquiv p i j hij b b' hs honly C u x)).val =
        u.val (rowCircleCoordinateEquiv p i b C x).val := by
    change (R (R.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hphysical := rowCircleCoordinateEquivAt_physical p j b' C s hs
    (regularCoordinatePairingEquiv p i j hij b b' hs honly C u x)
  rw [hz] at hphysical
  exact hphysical

namespace OverlapWickWitness

/-- The unrestricted local transport carries each original source slot to
its actual global Wick mate. No equality of slot ordinals is imposed. -/
theorem regularRowTransport_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p)
    (i j : Fin k) (hij : i ≠ j) (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) (a : (τ i).RowSlot b) :
    W.mate (rowSlotOccurrence i b a) =
      rowSlotOccurrence j b' ((W.regularRowTransport i j hij b b' hs honly).val a) := by
  let s := Quotient.mk p.square ⟨i, b⟩
  let C := Quotient.mk p.circle ⟨i, a.1⟩
  let x : RowCircleFiber p i b C := ⟨a, rfl⟩
  have hsource : actualCoordinateSlotEquiv p
      ⟨(s, C), (rowCircleCoordinateEquiv p i b C x).val⟩ =
        rowSlotOccurrence i b a := rfl
  change W.mate (rowSlotOccurrence i b a) =
    rowSlotOccurrence j b'
      (regularCoordinatePairingEquiv p i j hij b b' hs honly C (W (s, C)) x).val
  calc
    W.mate (rowSlotOccurrence i b a) = actualCoordinateSlotEquiv p
        ⟨(s, C), (W (s, C)).val (rowCircleCoordinateEquiv p i b C x).val⟩ := by
      rw [← hsource, mate_tagged]
    _ = _ := regularCoordinatePairingEquiv_physical p i j hij b b' hs honly C (W (s, C)) x

end OverlapWickWitness

/-- Pointwise compatibility in the full `regularSquareWickEquiv` interface,
for direct use in an arbitrary actual component transport. -/
theorem regularSquareWickEquiv_mate
    {k : ℕ} {τ : Fin k → BipartiteShape} {p : TraceOverlapPattern τ}
    (W : OverlapWickWitness p)
    (i j : Fin k) (hij : i ≠ j) (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) (a : (τ i).RowSlot b) :
    let f := regularSquareWickEquiv p i j hij b b' hs honly
      (fun C => W (Quotient.mk p.square ⟨i, b⟩, C))
    W.mate (rowSlotOccurrence i b a) = rowSlotOccurrence j b' (f.val a) :=
  W.regularRowTransport_mate i j hij b b' hs honly a

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
