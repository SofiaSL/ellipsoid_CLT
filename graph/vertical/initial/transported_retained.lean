import graph.vertical.initial.sparse_original_edges
import graph.vertical.initial.original_slot_pool_budget
import graph.vertical.initial.pruning.port

/-!
# Transported retained

This module collects the following parts, each in its own section:

- `transported_retained_rows`: Original row and factor structure on transported retained ports
- `transported_retained_circles`: Exact circle geometry of the transported remainder
-/

/-! ## `transported_retained_rows` -/

section

/-! # Original row and factor structure on transported retained ports

The partner vector fixes the injection of current ports into original
slots. Each resulting physical row fiber has at most four ports, and has
exactly four if no original removed endpoint meets the row. The actual
remainder is a colored Wick pairing in these transported ORIGINAL factor
colors. No unchanged physical-row or full component-coverage claim is made.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem sparseLiftedRetainedSlot_injective {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) :
    Function.Injective (sparseLiftedRetainedSlot τ hshape D t) := by
  intro r s h
  have hi := (sparseCircleCoordinates τ hshape D).symm.injective h
  have hr := (pruningPortRelabel _ _ t).injective hi
  have hf := congrArg (iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card) hr
  exact Sum.inl.inj (by simpa only [iteratedSlotsEquiv_rootInclusion] using hf)

noncomputable def transportedRetainedRow {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (r : RetainedCircleSlots τ D) : RowOccurrence τ :=
  slotRow τ (sparseLiftedRetainedSlot τ hshape D t r)

abbrev TransportedRowFiber {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (a : RowOccurrence τ) :=
  {r : RetainedCircleSlots τ D // transportedRetainedRow τ hshape D t r=a}

/-- This is the correct retained-row size statement after sample-mixing
circle surgery: four is an upper bound until removed ports are excluded. -/
theorem transportedRowFiber_card_le_four {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (a : RowOccurrence τ) :
    Nat.card (TransportedRowFiber τ hshape D t a)≤4 := by
  let f : TransportedRowFiber τ hshape D t a → {z : FullSlots τ // slotRow τ z=a} :=
    fun r => ⟨sparseLiftedRetainedSlot τ hshape D t r.val,r.property⟩
  have hf : Function.Injective f := by
    intro r s h
    exact Subtype.ext (sparseLiftedRetainedSlot_injective τ hshape D t (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective f hf).trans_eq (actual_row_fiber_card τ hshape a)

def NoRemovedRowPort {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (a : RowOccurrence τ) : Prop :=
  ∀ i b,slotRow τ (sparseKnownOriginalSlot τ hshape D t i b)≠a

/-- Excluding the actual removed endpoints supplies every original row
port, with no additional unknown address in the equivalence. -/
noncomputable def transportedRowFiberEquivOfNoRemoved {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (t : SparsePruningPartners τ D) (a : RowOccurrence τ)
    (hn : NoRemovedRowPort τ hshape D t a) :
    TransportedRowFiber τ hshape D t a ≃ {z : FullSlots τ // slotRow τ z=a} :=
  Equiv.ofBijective
    (fun r => ⟨sparseLiftedRetainedSlot τ hshape D t r.val,r.property⟩) (by
      constructor
      · intro r s h
        exact Subtype.ext (sparseLiftedRetainedSlot_injective τ hshape D t (congrArg Subtype.val h))
      · intro z
        rcases sparse_original_slot_covered τ hshape D t z.val with ⟨r,hr⟩ | ⟨i,b,hi⟩
        · have hrow : transportedRetainedRow τ hshape D t r=a :=
            (congrArg (slotRow τ) hr).symm.trans z.property
          exact ⟨⟨r,hrow⟩,Subtype.ext hr.symm⟩
        · exact False.elim (hn i b ((congrArg (slotRow τ) hi).symm.trans z.property)))

theorem transportedRowFiber_card_eq_four_of_no_removed {K : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (TraceCircleIndex τ)) (t : SparsePruningPartners τ D)
    (a : RowOccurrence τ) (hn : NoRemovedRowPort τ hshape D t a) :
    Nat.card (TransportedRowFiber τ hshape D t a)=4 :=
  (Nat.card_congr (transportedRowFiberEquivOfNoRemoved τ hshape D t a hn)).trans
    (actual_row_fiber_card τ hshape a)

/-- Original factor colors are retained through the record-only port map.
The remainder is therefore a GENUINE colored Wick pairing in this map,
not an arbitrarily assumed original physical-row matching. -/
noncomputable def transportedColoredRemainder {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) :
    Wick.Pairing (fun r : RetainedCircleSlots τ D =>
      (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W) r).1) := by
  let Q := sparseCircleRemainder τ hshape D W
  refine ⟨Q.val,Q.property.1,?_⟩
  intro r hr
  have hne := W.property.2
    (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W) r)
  apply hne
  rw [sparse_lifted_retained_mate]
  exact hr

@[simp] theorem transportedColoredRemainder_mate {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Wick.Pairing (fun z : FullSlots τ => z.1)) (r : RetainedCircleSlots τ D) :
    (transportedColoredRemainder τ hshape D W).val r=
      (sparseCircleRemainder τ hshape D W).val r := rfl

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `transported_retained_circles` -/

section

/-! # Exact circle geometry of the transported remainder

Retained physical circles keep their two displayed ports. Their lifted
ORIGINAL slots have the same actual circle class, even when their physical
row or physical circle node changes. The genuine remainder preserves these
circle classes. After the sparse exceptional cut, every class has at most
four retained ports. No normal-component coverage is inferred.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- A literal retained physical port is the corresponding root coordinate
before any record-dependent permutation is applied. -/
theorem sparseCircleCoordinates_retained_root {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (r : RetainedCircleSlots τ D) :
    sparseCircleCoordinates τ hshape D (physicalSlot τ r.1.val r.2)=
      rootInclusion (RetainedCircleSlots τ D) D.card r := by
  apply (iteratedSlotsEquiv (RetainedCircleSlots τ D) D.card).injective
  rw [sparseCircleCoordinates_retained,iteratedSlotsEquiv_rootInclusion]

/-- The lifted original slot retains its actual circle CLASS. Its physical
circle NODE, like its physical row, may change during surgery. -/
theorem sparseLiftedRetainedSlot_circleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (TraceCircleIndex τ)) (W : Pairing p (fun _ => 0))
    (r : RetainedCircleSlots τ D) :
    circleClass p (slotCircle τ
      (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val) r))=
      circleClass p r.1.val := by
  have h := sparseCircle_pruningPortRelabel_preserves_circleClass p hshape D W
    (physicalSlot τ r.1.val r.2)
  dsimp only at h
  rw [sparseCircleCoordinates_retained_root] at h
  change Quotient.mk p.circle (factorCircle τ
    (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val) r).1)=
      Quotient.mk p.circle (factorCircle τ (physicalSlot τ r.1.val r.2).1) at h
  simpa only [←circleClass_slotCircle,slotCircle_physicalSlot] using h

/-- The actual contracted matching preserves the original quotient class
of its fixed retained physical circle labels. -/
theorem sparse_remainder_preserves_retained_circleClass {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (D : Finset (TraceCircleIndex τ))
    (W : Pairing p (fun _ => 0)) (r : RetainedCircleSlots τ D) :
    circleClass p ((sparseCircleRemainder τ hshape D W.val).val r).1.val=
      circleClass p r.1.val := by
  have h := congrArg Prod.snd (W.property
    (sparseLiftedRetainedSlot τ hshape D (sparsePruningPartners τ hshape D W.val) r))
  rw [sparse_lifted_retained_mate] at h
  simpa only [coordinateClass,←circleClass_slotCircle,
    sparseLiftedRetainedSlot_circleClass] using h

abbrev RetainedCircleClassPorts {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (D : Finset (TraceCircleIndex τ)) (C : Quotient p.circle) :=
  {r : RetainedCircleSlots τ D // circleClass p r.1.val=C}

/-- Exact regrouping of the remaining ports by their actual circle class. -/
noncomputable def retainedCircleClassPortsEquiv {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (D : Finset (TraceCircleIndex τ)) (C : Quotient p.circle) :
    RetainedCircleClassPorts p D C ≃
      (Σ c : ↥(PhysicalClassSupport p C \ D),PhysicalCircleSlots τ c.val) where
  toFun r := ⟨⟨r.val.1.val,Finset.mem_sdiff.mpr
    ⟨(mem_PhysicalClassSupport p C _).mpr r.property,r.val.1.property⟩⟩,r.val.2⟩
  invFun z := ⟨⟨⟨z.1.val,(Finset.mem_sdiff.mp z.1.property).2⟩,z.2⟩,
    (mem_PhysicalClassSupport p C _).mp (Finset.mem_sdiff.mp z.1.property).1⟩
  left_inv r := by rcases r with ⟨⟨⟨c,hc⟩,x⟩,hC⟩;rfl
  right_inv z := by rcases z with ⟨⟨c,hc⟩,x⟩;rfl

/-- Two physical ports for each retained physical circle, with no hidden
slot multiplicity or untransported-row assumption. -/
theorem retainedCircleClassPorts_card {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (D : Finset (TraceCircleIndex τ)) (C : Quotient p.circle) :
    Nat.card (RetainedCircleClassPorts p D C)=2*(PhysicalClassSupport p C \ D).card := by
  rw [Nat.card_congr (retainedCircleClassPortsEquiv p D C),Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [physicalCircleSlots_card τ hshape,Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,smul_eq_mul,Nat.mul_comm]

/-- At the actual J+L sparse support every residual circle class has at
most four ports. This does not assert cross-entry or a component seed. -/
theorem exceptionalRetainedCircleClassPorts_card_le_four {K : ℕ}
    {τ : Fin K → FramedShape} (p : Pattern τ)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (C : Quotient p.circle) :
    Nat.card (RetainedCircleClassPorts p (exceptionalPhysicalCircles p) C)≤4 := by
  rw [retainedCircleClassPorts_card p hshape]
  have h := retained_physical_class_card_le_two p C
  omega

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
