import graph.vertical.initial.cycle.dictionary_update
import graph.vertical.initial.seeded.cycle
import graph.vertical.initial.actual.seeded_cycle

/-! # Computed cycle dictionary and processed-node updates

The seed target and reader edge list determine the update without a mate
oracle. Actual writer coverage proves that the computed node set is exactly
one physical component. The processed union grows and stays component closed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [DecidableEq C]

def readerCycleEdges (x seedTarget : C×Bool) (r : Record (C×Bool)) :
    List ((C×Bool)×(C×Bool)) := (x,seedTarget)::r.edges

def readerCycleNodes (x seedTarget : C×Bool) (r : Record (C×Bool)) : Finset C :=
  CycleDictionary.nodeEndpoints Prod.fst (readerCycleEdges x seedTarget r)

def readerCycleDictionary (D : (C×Bool)→ Option (C×Bool))
    (x seedTarget : C×Bool) (r : Record (C×Bool)) : (C×Bool)→ Option (C×Bool) :=
  CycleDictionary.putEdges D (readerCycleEdges x seedTarget r)

def processedCycleUpdate (Z : Finset C) (x seedTarget : C×Bool)
    (r : Record (C×Bool)) : Finset C := Z∪readerCycleNodes x seedTarget r

/-- Membership of the literal seed is unconditional, even before any
actual pairing has certified the returned reader edge list. -/
theorem seed_mem_readerCycleNodes (x seedTarget : C×Bool) (r : Record (C×Bool)) :
    x.1∈readerCycleNodes x seedTarget r := by
  change x.1∈CycleDictionary.nodeEndpoints Prod.fst ((x,seedTarget)::r.edges)
  rw [CycleDictionary.mem_nodeEndpoints]
  exact ⟨(x,seedTarget),List.mem_cons_self,Or.inl rfl⟩

theorem processedCycleUpdate_card_lt (Z : Finset C) (x seedTarget : C×Bool)
    (r : Record (C×Bool)) (hx : x.1∉Z) : Z.card<(processedCycleUpdate Z x seedTarget r).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left,?_⟩
  intro he
  have hm : x.1∈processedCycleUpdate Z x seedTarget r :=
    Finset.mem_union_right Z (seed_mem_readerCycleNodes x seedTarget r)
  rw [←he] at hm
  exact hx hm

/-- A local invariant for unions of complete actual components. -/
def NodesClosed (S : Setoid C) (Z : Finset C) : Prop :=
  ∀ c∈Z,∀ d,S.r c d → d∈Z

theorem nodesClosed_union (S : Setoid C) (Z N : Finset C)
    (hZ : NodesClosed S Z) (hN : NodesClosed S N) : NodesClosed S (Z∪N) := by
  intro c hc d hcd
  rcases Finset.mem_union.mp hc with hc|hc
  · exact Finset.mem_union_left N (hZ c hc d hcd)
  · exact Finset.mem_union_right Z (hN c hc d hcd)

end

section
variable {C : Type} [Fintype C] [DecidableEq C]

theorem readerCycleNodes_mem_iff (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (c : C) :
    c∈readerCycleNodes x (P.val x) r ↔ (mateNodeSetoid P).r x.1 c := by
  change c∈CycleDictionary.nodeEndpoints Prod.fst (seededEdges P x r) ↔ _
  rw [CycleDictionary.mem_nodeEndpoints]
  constructor
  · rintro ⟨e,he,hc|hc⟩
    · rw [hc]
      exact (seededEdges_endpoints_component P known x r hw e he).1
    · rw [hc]
      exact (seededEdges_endpoints_component P known x r hw e he).2
  · intro hc
    obtain ⟨e,he,hsource|htarget⟩ := seededEdges_cover_component P known x r hw (c,false) hc
    · exact ⟨e,he,Or.inl (congrArg Prod.fst hsource).symm⟩
    · exact ⟨e,he,Or.inr (congrArg Prod.fst htarget).symm⟩

theorem readerCycleNodes_eq_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) :
    readerCycleNodes x (P.val x) r=Finset.univ.filter (fun c => (mateNodeSetoid P).r x.1 c) := by
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact readerCycleNodes_mem_iff P known x r hw c

theorem readerCycleDictionary_sound (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hs : CycleDictionary.Sound P.val known) (hw : writeSeededCycle P known x=some r) :
    CycleDictionary.Sound P.val (readerCycleDictionary known x (P.val x) r) :=
  CycleDictionary.putEdges_sound P.val P.property.1 known (seededEdges P x r) hs
    (fun e he => (seededEdges_actual P known x r hw e he).symm)

theorem readerCycleDictionary_extends (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hs : CycleDictionary.Sound P.val known) (hw : writeSeededCycle P known x=some r) :
    CycleDictionary.Extends known (readerCycleDictionary known x (P.val x) r) :=
  CycleDictionary.putEdges_extends P.val P.property.1 known (seededEdges P x r) hs
    (fun e he => (seededEdges_actual P known x r hw e he).symm)

/-- Actual coverage certifies every port over the newly processed nodes,
including target ports that were never writer queries. -/
theorem readerCycleDictionary_defines_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hs : CycleDictionary.Sound P.val known) (hw : writeSeededCycle P known x=some r)
    (y : C×Bool) (hy : (mateNodeSetoid P).r x.1 y.1) :
    readerCycleDictionary known x (P.val x) r y=some (P.val y) := by
  have hedges : ∀ e∈seededEdges P x r,P.val e.1=e.2 :=
    fun e he => (seededEdges_actual P known x r hw e he).symm
  obtain ⟨e,he,hsource|htarget⟩ := seededEdges_cover_component P known x r hw y hy
  · have hh := CycleDictionary.putEdges_source P.val P.property.1 known
      (seededEdges P x r) hs hedges e he
    rw [hsource] at hh
    have hp : P.val y=e.2 := by simpa only [hsource] using hedges e he
    rw [hp]
    exact hh
  · have hh := CycleDictionary.putEdges_target P.val P.property.1 known
      (seededEdges P x r) hs hedges e he
    have hp : P.val e.2=e.1 := by rw [←hedges e he];exact P.property.1 _
    rw [htarget] at hh hp
    rw [hp]
    exact hh

theorem readerCycleNodes_closed (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) :
    NodesClosed (mateNodeSetoid P) (readerCycleNodes x (P.val x) r) := by
  intro c hc d hcd
  apply (readerCycleNodes_mem_iff P known x r hw d).mpr
  exact (mateNodeSetoid P).trans ((readerCycleNodes_mem_iff P known x r hw c).mp hc) hcd

theorem processedCycleUpdate_closed (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (Z : Finset C)
    (hZ : NodesClosed (mateNodeSetoid P) Z) :
    NodesClosed (mateNodeSetoid P) (processedCycleUpdate Z x (P.val x) r) :=
  nodesClosed_union _ _ _ hZ (readerCycleNodes_closed P known x r hw)

theorem readerCycleNodes_disjoint_old (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (Z : Finset C)
    (hZ : NodesClosed (mateNodeSetoid P) Z) (hx : x.1∉Z) :
    Disjoint Z (readerCycleNodes x (P.val x) r) := by
  apply Finset.disjoint_left.mpr
  intro c hc hn
  have hr := (readerCycleNodes_mem_iff P known x r hw c).mp hn
  exact hx (hZ c hc x.1 ((mateNodeSetoid P).symm hr))

omit [Fintype C] in
/-- Common seed target and common reader edges synchronize both computed
node and dictionary updates, independent of either underlying matching. -/
theorem readerCycle_updates_eq_of_inputs_eq
    (D E : (C×Bool)→ Option (C×Bool)) (x target : C×Bool) (r s : Record (C×Bool))
    (hD : D=E) (he : r.edges=s.edges) :
    readerCycleNodes x target r=readerCycleNodes x target s ∧
      readerCycleDictionary D x target r=readerCycleDictionary E x target s := by
  constructor
  · simp only [readerCycleNodes,readerCycleEdges,he]
  · simp only [readerCycleDictionary,readerCycleEdges,hD,he]

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton AlternatingCycle CycleWalk

variable {K : ℕ} (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))

/-- Actual original-slot reader update; both seed endpoints are common
literal data and the remaining edges are reconstructed by the reader. -/
noncomputable def actualReaderCycleNodes (z seedTarget : FullSlots τ)
    (r : Record (TraceCircleIndex τ×Bool)) : Finset (TraceCircleIndex τ) :=
  readerCycleNodes (fullFlatPortEquiv τ hshape z) (fullFlatPortEquiv τ hshape seedTarget) r

theorem actualReaderCycleNodes_seed_mem (z seedTarget : FullSlots τ)
    (r : Record (TraceCircleIndex τ×Bool)) :
    slotCircle τ z∈actualReaderCycleNodes τ hshape z seedTarget r := by
  have h := seed_mem_readerCycleNodes (fullFlatPortEquiv τ hshape z)
    (fullFlatPortEquiv τ hshape seedTarget) r
  simpa only [fullFlatPortEquiv_fst,actualReaderCycleNodes] using h

theorem actualReaderCycleNodes_mem_iff (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r) (c : TraceCircleIndex τ) :
    c∈actualReaderCycleNodes τ hshape z (W.val z) r ↔
      (mateCircleSetoid W).r (slotCircle τ z) c := by
  have h := readerCycleNodes_mem_iff (flatPhysicalPairing τ hshape W) known
    (fullFlatPortEquiv τ hshape z) r hw c
  rw [flatPhysicalPairing_mate,flatPhysicalPairing_mateNodeSetoid] at h
  simpa only [fullFlatPortEquiv_fst,actualReaderCycleNodes] using h

theorem actualReaderCycleNodes_eq_support (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r) :
    actualReaderCycleNodes τ hshape z (W.val z) r=
      mateCircleSupport W (Quotient.mk (mateCircleSetoid W) (slotCircle τ z)) := by
  ext c
  rw [actualReaderCycleNodes_mem_iff τ hshape W known z r hw c]
  simp only [mateCircleSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => Quotient.sound ((mateCircleSetoid W).symm h),
    fun h => (mateCircleSetoid W).symm (Quotient.exact h)⟩

theorem actualReaderCycleNodes_card_growth (Z : Finset (TraceCircleIndex τ))
    (z seedTarget : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hz : slotCircle τ z∉Z) :
    Z.card<(Z∪actualReaderCycleNodes τ hshape z seedTarget r).card := by
  have h := processedCycleUpdate_card_lt Z (fullFlatPortEquiv τ hshape z)
    (fullFlatPortEquiv τ hshape seedTarget) r (by simpa only [fullFlatPortEquiv_fst] using hz)
  exact h

theorem actualReaderCycleNodes_closed (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r) :
    NodesClosed (mateCircleSetoid W) (actualReaderCycleNodes τ hshape z (W.val z) r) := by
  intro c hc d hcd
  apply (actualReaderCycleNodes_mem_iff τ hshape W known z r hw d).mpr
  exact (mateCircleSetoid W).trans ((actualReaderCycleNodes_mem_iff τ hshape W known z r hw c).mp hc) hcd

theorem actualProcessedCycleUpdate_closed (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r)
    (Z : Finset (TraceCircleIndex τ)) (hZ : NodesClosed (mateCircleSetoid W) Z) :
    NodesClosed (mateCircleSetoid W) (Z∪actualReaderCycleNodes τ hshape z (W.val z) r) :=
  nodesClosed_union _ _ _ hZ (actualReaderCycleNodes_closed τ hshape W known z r hw)


theorem actualReaderCycleNodes_disjoint_old (W : RawPairing τ (fun _ => 0))
    (known : (TraceCircleIndex τ×Bool)→ Option (TraceCircleIndex τ×Bool))
    (z : FullSlots τ) (r : Record (TraceCircleIndex τ×Bool))
    (hw : actualWriteSeededCycle τ hshape W known z=some r)
    (Z : Finset (TraceCircleIndex τ)) (hZ : NodesClosed (mateCircleSetoid W) Z)
    (hz : slotCircle τ z∉Z) : Disjoint Z (actualReaderCycleNodes τ hshape z (W.val z) r) := by
  apply Finset.disjoint_left.mpr
  intro c hc hn
  have hr := (actualReaderCycleNodes_mem_iff τ hshape W known z r hw c).mp hn
  exact hz (hZ c hc (slotCircle τ z) ((mateCircleSetoid W).symm hr))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
