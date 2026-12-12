import graph.vertical.initial.full.trace
import graph.finite.partition.opened_kernel
import graph.vertical.initial.circle.budget_ledger
import graph.vertical.initial.completed

/-!
# Mate cycle cost

This module collects the following parts, each in its own section:

- `terminal_network_closure`: Local terminal closure covers the original physical trace network
- `original_slot_frontier`: An unfinished original trace exploration has a known-row frontier
- `mate_cycle_cost`: Actual physical mate-cycle continuation is paid by marked classes
-/

/-! ## `terminal_network_closure` -/

section

/-! # Local terminal closure covers the original physical trace network

Roots are initially known. At a terminal exploration state every circle
incident to a known row is processed, and every old row incident to a
processed circle is known. Actual network connectedness then forces all
original rows and circles to be covered. No global cover is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- Local terminal row/circle closure propagates along the proved original
network paths. It does not assume coverage of its unknown components. -/
theorem terminal_network_closure {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hrow : ∀ a∈A,∀ c,NetworkIncidence τ a c → c∈Z)
    (hold : ∀ a : OldRow τ,∀ c∈Z,
      NetworkIncidence τ (Sum.inl a) c → (Sum.inl a : RowOccurrence τ)∈A) :
    A=Finset.univ ∧ Z=Finset.univ := by
  let Good : NetworkVertex τ → Prop := Sum.elim (fun a => a∈A) (fun c => c∈Z)
  have hstep {x y : NetworkVertex τ} (hxy : NetworkAdjacent τ x y)
      (hx : Good x) : Good y := by
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hxy.elim
      | inr c => exact hrow a hx c hxy
    | inr c =>
      cases y with
      | inr d => exact hxy.elim
      | inl a =>
        cases a with
        | inl a => exact hold a c hx hxy
        | inr b => exact hroot b
  have hall (x : NetworkVertex τ) : Good x := by
    have hr := network_connected τ hK hshape x
    induction hr with
    | refl => exact hroot ⟨0,hK⟩
    | tail _ h ih => exact hstep h ih
  constructor
  · ext a
    simp only [Finset.mem_univ,iff_true]
    exact hall (Sum.inl a)
  · ext c
    simp only [Finset.mem_univ,iff_true]
    exact hall (Sum.inr c)

/-- The same coverage conclusion in literal full-slot incidence form,
ready for a mate dictionary and whole-cycle processed-node invariant. -/
theorem terminal_original_slot_closure {K : ℕ} (τ : Fin K → FramedShape)
    (hK : 0< K) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hrow : ∀ z : FullSlots τ,slotRow τ z∈A → slotCircle τ z∈Z)
    (hold : ∀ (a : OldRow τ) (z : FullSlots τ),slotRow τ z=Sum.inl a →
      slotCircle τ z∈Z → (Sum.inl a : RowOccurrence τ)∈A) :
    A=Finset.univ ∧ Z=Finset.univ := by
  apply terminal_network_closure τ hK hshape A Z hroot
  · intro a ha c hac
    obtain ⟨z,hzr,hzc⟩ := networkIncidence_exists_slot τ hac
    have hz : slotRow τ z∈A := by rw [hzr];exact ha
    have hc := hrow z hz
    simpa only [hzc] using hc
  · intro a c hc hac
    obtain ⟨z,hzr,hzc⟩ := networkIncidence_exists_slot τ hac
    apply hold a z hzr
    simpa only [hzc] using hc

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `original_slot_frontier` -/

section

/-! # An unfinished original trace exploration has a known-row frontier

All roots are known, and processed circles have exposed their incident old
rows. If processing is not finished, terminal closure gives an actual
original slot on a known row in an unprocessed circle. A sound dictionary
covering known rows therefore supplies its literal mate as a cycle seed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

noncomputable def frontierSlots {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) :
    Finset (FullSlots τ) :=
  Finset.univ.filter (fun z => slotRow τ z∈A ∧ slotCircle τ z∉Z)

@[simp] theorem mem_frontierSlots {K : ℕ} (τ : Fin K → FramedShape)
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ)) (z : FullSlots τ) :
    z∈frontierSlots τ A Z ↔ slotRow τ z∈A ∧ slotCircle τ z∉Z := by
  simp only [frontierSlots,Finset.mem_filter,Finset.mem_univ,true_and]

/-- This is an actual original-slot frontier; a complete component cover
is not assumed. The only closure premise concerns already processed nodes. -/
theorem exists_known_row_unprocessed_circle_slot {K : ℕ}
    (τ : Fin K → FramedShape) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hold : ∀ (a : OldRow τ) (z : FullSlots τ),slotRow τ z=Sum.inl a →
      slotCircle τ z∈Z → (Sum.inl a : RowOccurrence τ)∈A)
    (hZ : Z≠Finset.univ) :
    ∃ z : FullSlots τ,slotRow τ z∈A ∧ slotCircle τ z∉Z := by
  by_contra hn
  have hrow : ∀ z : FullSlots τ,slotRow τ z∈A → slotCircle τ z∈Z := by
    intro z hz
    by_contra hzc
    exact hn ⟨z,hz,hzc⟩
  exact hZ (terminal_original_slot_closure τ hK hshape A Z hroot hrow hold).2

theorem frontierSlots_nonempty {K : ℕ} (τ : Fin K → FramedShape) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hold : ∀ (a : OldRow τ) (z : FullSlots τ),slotRow τ z=Sum.inl a →
      slotCircle τ z∈Z → (Sum.inl a : RowOccurrence τ)∈A)
    (hZ : Z≠Finset.univ) : (frontierSlots τ A Z).Nonempty := by
  obtain ⟨z,hz⟩ := exists_known_row_unprocessed_circle_slot τ hK hshape A Z hroot hold hZ
  exact ⟨z,(mem_frontierSlots τ A Z z).mpr hz⟩

/-- A partial original-mate dictionary needs only soundness and coverage of
known rows. Its next actual known edge enters an unprocessed physical node. -/
theorem exists_known_frontier_seed {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hold : ∀ (a : OldRow τ) (z : FullSlots τ),slotRow τ z=Sum.inl a →
      slotCircle τ z∈Z → (Sum.inl a : RowOccurrence τ)∈A)
    (hZ : Z≠Finset.univ) (known : FullSlots τ → Option (FullSlots τ))
    (hsound : ∀ z y,known z=some y → W.val.val z=y)
    (hdefined : ∀ z : FullSlots τ,slotRow τ z∈A → ∃ y,known z=some y) :
    ∃ z y : FullSlots τ,slotRow τ z∈A ∧ slotCircle τ z∉Z ∧
      known z=some y ∧ W.val.val z=y := by
  obtain ⟨z,hzA,hzZ⟩ :=
    exists_known_row_unprocessed_circle_slot τ hK hshape A Z hroot hold hZ
  obtain ⟨y,hy⟩ := hdefined z hzA
  exact ⟨z,y,hzA,hzZ,hy,hsound z y hy⟩

/-- Convenience form for a dictionary already specified by exact original
mates on every slot of the known rows. -/
theorem exists_known_frontier_seed_of_exact_dictionary
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (hK : 0< K)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (A : Finset (RowOccurrence τ)) (Z : Finset (TraceCircleIndex τ))
    (hroot : ∀ b : Fin K,(Sum.inr b : RowOccurrence τ)∈A)
    (hold : ∀ (a : OldRow τ) (z : FullSlots τ),slotRow τ z=Sum.inl a →
      slotCircle τ z∈Z → (Sum.inl a : RowOccurrence τ)∈A)
    (hZ : Z≠Finset.univ) (known : FullSlots τ → Option (FullSlots τ))
    (hexact : ∀ z : FullSlots τ,slotRow τ z∈A → known z=some (W.val.val z)) :
    ∃ z : FullSlots τ,slotRow τ z∈A ∧ slotCircle τ z∉Z ∧
      known z=some (W.val.val z) := by
  obtain ⟨z,hzA,hzZ⟩ :=
    exists_known_row_unprocessed_circle_slot τ hK hshape A Z hroot hold hZ
  exact ⟨z,hzA,hzZ,hexact z hzA⟩

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `mate_cycle_cost` -/

section

/-! # Actual physical mate-cycle continuation is paid by marked classes

The cycle relation below uses only original physical mate edges. Literal
circle marks can merge its components, never split them. The finite
refinement inequality therefore pays actual cycle continuation from the
existing marked-circle ledger, including after genuine root completion.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival OriginalEstimatesProof RootSkeleton
open FinitePartitionContinuation

/-- Mate edges only: no stored row or circle mark is a generator. -/
inductive MateCircleStep {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (P : RawPairing τ k) : TraceCircleIndex τ → TraceCircleIndex τ → Prop
  | mate (x : GlobalSlots (copyDegree τ k)) : MateCircleStep P
      (physicalCircle τ (factorCircle τ (P.val x).1))
      (physicalCircle τ (factorCircle τ x.1))

def mateCircleSetoid {K : ℕ} {τ : Fin K → FramedShape} {k : Fin K → Fin 5}
    (P : RawPairing τ k) : Setoid (TraceCircleIndex τ) :=
  Relation.EqvGen.setoid (MateCircleStep P)

noncomputable def mateCircleSupport {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (C : Quotient (mateCircleSetoid P)) :
    Finset (TraceCircleIndex τ) :=
  Finset.univ.filter (fun c => Quotient.mk (mateCircleSetoid P) c=C)

noncomputable def mateCircleContinuationCost {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) : ℕ :=
  ∑ C : Quotient (mateCircleSetoid P),((mateCircleSupport P C).card-2)

theorem mateCircleSetoid_mate {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (x : GlobalSlots (copyDegree τ k)) :
    (mateCircleSetoid P).r
      (physicalCircle τ (factorCircle τ (P.val x).1))
      (physicalCircle τ (factorCircle τ x.1)) :=
  Relation.EqvGen.rel _ _ (MateCircleStep.mate x)

/-- Adding the actual stored marks is a coarsening, with no redundancy
assumption on those marks. -/
theorem mateCircleSetoid_le_marked {K : ℕ} {τ : Fin K → FramedShape}
    {k : Fin K → Fin 5} (P : RawPairing τ k) (M : CollisionMarks τ) :
    mateCircleSetoid P≤ physicalCircleSetoid P M := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x => exact Relation.EqvGen.rel _ _ (PhysicalCircleStep.mate x)

/-- Actual coordinate preservation maps every mate-only component into one
class of the supplied genuine rooted pattern. -/
theorem mateCircleSetoid_le_actual {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) :
    mateCircleSetoid W.val≤ Setoid.ker (circleClass p) := by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | mate x =>
    change circleClass p (physicalCircle τ (factorCircle τ (W.val.val x).1))=
      circleClass p (physicalCircle τ (factorCircle τ x.1))
    rw [circleClass_physicalCircle,circleClass_physicalCircle]
    exact congrArg Prod.snd (W.property x)

noncomputable def mateCircleClassMap {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) :
    Quotient (mateCircleSetoid W.val) → Quotient p.circle :=
  Quotient.lift (circleClass p) (fun _ _ h => mateCircleSetoid_le_actual p k W h)

@[simp] theorem mateCircleClassMap_mk {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (c : TraceCircleIndex τ) :
    mateCircleClassMap p k W (Quotient.mk (mateCircleSetoid W.val) c)=circleClass p c := rfl

/-- The actual cost refinement holds for every active sector, independently
of markedness, minimality, or any supplied reconstruction/count bound. -/
theorem mateCircleContinuationCost_le_actual {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) :
    mateCircleContinuationCost W.val≤ circleContinuationCost p := by
  have h := continuationCost_le_of_factorization
    (Quotient.mk (mateCircleSetoid W.val)) (circleClass p)
    (mateCircleClassMap p k W) (fun _ => rfl)
  have hleft : continuationCost (Quotient.mk (mateCircleSetoid W.val))=
      mateCircleContinuationCost W.val := by
    unfold continuationCost mateCircleContinuationCost
    apply Finset.sum_congr
    · ext C
      simp
    · intro C _
      have hf : fiberSupport (Quotient.mk (mateCircleSetoid W.val)) C=
          mateCircleSupport W.val C := by
        ext c
        simp only [fiberSupport,mateCircleSupport,Finset.mem_filter,
          Finset.mem_univ,true_and]
      exact congrArg (fun s : Finset (TraceCircleIndex τ) => s.card-2) hf
  have hright : continuationCost (circleClass p)=circleContinuationCost p := by
    unfold continuationCost circleContinuationCost
    apply Finset.sum_congr
    · ext C
      simp
    · intro C _
      have hf : fiberSupport (circleClass p) C=PhysicalClassSupport p C := by
        ext c
        simp only [fiberSupport,PhysicalClassSupport,Finset.mem_filter,
          Finset.mem_univ,true_and]
      exact congrArg (fun s : Finset (TraceCircleIndex τ) => s.card-2) hf
  rw [hleft,hright] at h
  exact h

/-- The four-root mate cycles are paid by the ORIGINAL active-sector
minimal pattern with the SAME compatible realized literal marks. -/
theorem completed_mate_cycle_cost_le_original_minimal
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) :
    mateCircleContinuationCost (allRootsPairing p k hm W).val≤
      circleContinuationCost (minimalPattern W (literalMarks τ z) hM) := by
  have h := mateCircleContinuationCost_le_actual
    (minimalPattern (allRootsPairing p k hm W) (literalMarks τ z) hM) (fun _ => 0)
    (minimalPairing (allRootsPairing p k hm W) (literalMarks τ z) hM)
  change mateCircleContinuationCost (allRootsPairing p k hm W).val≤
    circleContinuationCost
      (minimalPattern (allRootsPairing p k hm W) (literalMarks τ z) hM) at h
  rw [minimalPattern_allRootsPairing p k hm W z hk hM] at h
  exact h

/-- The checked ledger now pays both TRUE mate-cycle continuation and the
conservative original-minimal root seed flags. This is not a global encoder. -/
theorem completed_mate_cycle_and_root_seed_cost_le
    {K : ℕ} {τ : Fin K → FramedShape} (p : Pattern τ) (k : Fin K → Fin 5)
    (hm : AllSectorMarked p k) (W : Pairing p k) (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (hK : 1< K) :
    mateCircleContinuationCost (allRootsPairing p k hm W).val+
        (rootCrossSeedCopies (minimalPattern W (literalMarks τ z) hM)).card≤
      (∑ b : Fin K,(middleCircleClasses (minimalPattern W (literalMarks τ z) hM) b).card)+
        (∑ b : Fin K,circleLoss (minimalPattern W (literalMarks τ z) hM) b) := by
  have hc := completed_mate_cycle_cost_le_original_minimal p k hm W z hk hM
  have hl := circle_continuation_and_root_seed_flags
    (minimalPattern W (literalMarks τ z) hM) hK
  omega

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
