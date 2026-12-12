import graph.offdiag.gram.boundary.core
import graph.offdiag.gram.clean.coordinate_classes
import graph.offdiag.gram.canonical.noncrossing_euler
import graph.offdiag.gram.minimal
import graph.offdiag.gram.zero.deficit_minimal
import graph.offdiag.gram.intrinsic.damaged_incidence

/-!
# One edge loop

This module collects the following parts, each in its own section:

- `enriched_boundary`: Literal dirty boundaries, including collapsed self-loops
- `one_edge_loop`: The literal one-edge Gram sample loop
-/

/-! ## `enriched_boundary` -/

section

/-! # Literal dirty boundaries, including collapsed self-loops

Both endpoints of every dirty non-tree anchor and every removed dirty
block are retained. A dirty self-loop has two original endpoint ports but
one simple incidence, so it is recorded explicitly rather than assigned
false even degree in the simple damaged tree.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance enrichedQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

noncomputable def gramOriginalEndpointClasses {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    Finset (Quotient p.sample) := {Quotient.mk p.sample e,Quotient.mk p.sample (nextIndex e)}

noncomputable def gramDirtyAnchorBoundaryClasses {k : ℕ} (p : GramWickPattern k) :
    Finset (Quotient p.sample) := (gramDirtyAnchorEdges p).biUnion (gramOriginalEndpointClasses p)

noncomputable def gramRemovedDirtyEdges {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Fin k) := (gramDamagedExtraIncidences p hk).biUnion (fun i =>
      match i.1 with | .inl _ => ∅ | .inr e => {e.val})

noncomputable def gramRemovedDirtyBoundaryClasses {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Quotient p.sample) := (gramRemovedDirtyEdges p hk).biUnion (gramOriginalEndpointClasses p)

noncomputable def gramEnrichedBoundaryClasses {k : ℕ} (p : GramWickPattern k) (hk : 0 < k) :
    Finset (Quotient p.sample) := gramPieceBoundaryClasses p hk∪
      gramDirtyAnchorBoundaryClasses p∪gramRemovedDirtyBoundaryClasses p hk

theorem gramOriginalEndpointClasses_card_le_two {k : ℕ} (p : GramWickPattern k) (e : Fin k) :
    (gramOriginalEndpointClasses p e).card≤2 := by
  simpa only [gramOriginalEndpointClasses,Finset.card_singleton] using
    Finset.card_insert_le (Quotient.mk p.sample e)
      ({Quotient.mk p.sample (nextIndex e)} : Finset (Quotient p.sample))

theorem gramDirtyAnchorBoundaryClasses_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyAnchorBoundaryClasses p).card≤4*(gramDimensionDeficit p).toNat := by
  have h := Finset.card_biUnion_le (s := gramDirtyAnchorEdges p)
    (t := gramOriginalEndpointClasses p)
  have hs : (∑ e∈gramDirtyAnchorEdges p,(gramOriginalEndpointClasses p e).card)≤
      2*(gramDirtyAnchorEdges p).card := by
    calc
      _≤∑ _e∈gramDirtyAnchorEdges p,2 := Finset.sum_le_sum (fun e _ =>
        gramOriginalEndpointClasses_card_le_two p e)
      _=_ := by simp [Nat.mul_comm]
  have hd := gramDirtyAnchorEdges_card_le_two_deficit p W hk
  exact h.trans (hs.trans (by omega))

set_option maxHeartbeats 800000 in
theorem gramRemovedDirtyEdges_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramRemovedDirtyEdges p hk).card≤2*(gramDimensionDeficit p).toNat := by
  have hlocal (i : GramDamagedIncidence p) :
      (match i.1 with | .inl _ => (∅ : Finset (Fin k)) | .inr e => {e.val}).card≤1 := by
    cases i.1 <;> simp
  calc
    _≤∑ i∈gramDamagedExtraIncidences p hk,
      (match i.1 with | .inl _ => (∅ : Finset (Fin k)) | .inr e => {e.val}).card :=
      Finset.card_biUnion_le
    _≤∑ _i∈gramDamagedExtraIncidences p hk,1 :=
      Finset.sum_le_sum (f := fun i : GramDamagedIncidence p =>
        (match i.1 with | .inl _ => (∅ : Finset (Fin k)) | .inr e => {e.val}).card)
        (g := fun _ => 1) (fun i _ => hlocal i)
    _=(gramDamagedExtraIncidences p hk).card := by simp
    _≤_ := gramDamagedExtraIncidences_card_le_two_deficit p W hk

theorem gramRemovedDirtyBoundaryClasses_card_le_four_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramRemovedDirtyBoundaryClasses p hk).card≤4*(gramDimensionDeficit p).toNat := by
  have h := Finset.card_biUnion_le (s := gramRemovedDirtyEdges p hk)
    (t := gramOriginalEndpointClasses p)
  have hs : (∑ e∈gramRemovedDirtyEdges p hk,(gramOriginalEndpointClasses p e).card)≤
      2*(gramRemovedDirtyEdges p hk).card := by
    calc
      _≤∑ _e∈gramRemovedDirtyEdges p hk,2 := Finset.sum_le_sum (fun e _ =>
        gramOriginalEndpointClasses_card_le_two p e)
      _=_ := by simp [Nat.mul_comm]
  have hd := gramRemovedDirtyEdges_card_le_two_deficit p W hk
  exact h.trans (hs.trans (by omega))

theorem gramEnrichedBoundaryClasses_card_le {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramEnrichedBoundaryClasses p hk).card≤16*(gramDimensionDeficit p).toNat+2 := by
  have h := Finset.card_union_le (gramPieceBoundaryClasses p hk∪gramDirtyAnchorBoundaryClasses p)
    (gramRemovedDirtyBoundaryClasses p hk)
  have h' := Finset.card_union_le (gramPieceBoundaryClasses p hk) (gramDirtyAnchorBoundaryClasses p)
  have h0 := gramPieceBoundaryClasses_card_le p W hk
  have h1 := gramDirtyAnchorBoundaryClasses_card_le_four_deficit p W hk
  have h2 := gramRemovedDirtyBoundaryClasses_card_le_four_deficit p W hk
  change (gramEnrichedBoundaryClasses p hk).card≤_ at h
  omega

theorem gramDirtyOriginalEdge_not_cleanAnchor {k : ℕ} (p : GramWickPattern k)
    (e : Fin k) (he : e∈gramDirtyOriginalEdges p) : e∉gramCleanAnchorEdges p := by
  intro hc
  have hm : e∈gramCleanCoveredEdges p := Finset.mem_biUnion.mpr ⟨e,hc,
    (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨0,rfl⟩⟩
  exact (Finset.mem_sdiff.mp he).2 hm

noncomputable def gramDirtyLoopEdges {k : ℕ} (p : GramWickPattern k) : Finset (Fin k) :=
  (gramDirtyOriginalEdges p).filter (fun e => p.sample.r e (nextIndex e))

theorem gramDirtyLoopEdges_subset_dirtyAnchors {k : ℕ} (p : GramWickPattern k) :
    gramDirtyLoopEdges p⊆gramDirtyAnchorEdges p := by
  intro e he
  obtain ⟨hed,hel⟩ := Finset.mem_filter.mp he
  refine (mem_gramDirtyAnchorEdges p e).mpr ⟨?_,gramDirtyOriginalEdge_not_cleanAnchor p e hed⟩
  intro ht
  have hr := gramDiscoveryTree_rank_lt p e ht
  have hc : Quotient.mk p.sample e=Quotient.mk p.sample (nextIndex e) := Quotient.sound hel
  rw [hc] at hr
  exact (lt_irrefl _) hr

theorem gramDirtyLoopEdges_card_le_two_deficit {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hk : 0 < k) :
    (gramDirtyLoopEdges p).card≤2*(gramDimensionDeficit p).toNat :=
  (Finset.card_le_card (gramDirtyLoopEdges_subset_dirtyAnchors p)).trans
    (gramDirtyAnchorEdges_card_le_two_deficit p W hk)

theorem gramDirtyCoordinate_nonTree_edge_dirtyAnchor {k : ℕ} (p : GramWickPattern k)
    (C : GramDirtyCoordinateClass p) (e : Fin k)
    (he : e∈coordinateEdgeSupport p C.val\gramDiscoveryTreeEdges p) :
    e∈gramDirtyAnchorEdges p := by
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp he
  refine (mem_gramDirtyAnchorEdges p e).mpr ⟨hn,?_⟩
  intro hc
  obtain ⟨u,hu⟩ := (mem_coordinateEdgeSupport_iff_exists p C.val e).mp hs
  exact (mem_gramDirtyCoordinateClasses p C.val).mp C.property
    ((mem_gramCleanCoordinateClasses p C.val).mpr ⟨(⟨e,hc⟩,u),hu⟩)

theorem gramRemovedDirtyEdges_of_extra {k : ℕ} (p : GramWickPattern k) (hk : 0 < k)
    (i : GramDamagedIncidence p) (hi : i∈gramDamagedExtraIncidences p hk)
    (e : gramDirtyOriginalEdges p) (he : i.1=Sum.inr e) : e.val∈gramRemovedDirtyEdges p hk := by
  apply Finset.mem_biUnion.mpr
  refine ⟨i,hi,?_⟩
  rw [he]
  exact Finset.mem_singleton_self _

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `one_edge_loop` -/

section

/-! # The literal one-edge Gram sample loop

Its four original factors pair outgoing/incoming at the same coordinate
port. Every actual one-edge Gram pairing is this same colored involution.
This is a genuine local unit, not a general block-closure assertion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance oneLoopQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramOnePattern_sample_eq (p : GramWickPattern 1) : p.sample=⊤ := by
  apply Setoid.ext
  intro i j
  change p.sample.r i j ↔ True
  constructor
  · intro _
    trivial
  · intro _
    have h : i=j := Subsingleton.elim _ _
    subst j
    exact p.sample.refl _

theorem gramOnePattern_coordinate_eq (p : GramWickPattern 1) :
    p.coordinate=Setoid.ker (fun c : GramCoordinateOccurrence 1 => c.2) := by
  apply Setoid.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  have hij : i=j := Subsingleton.elim _ _
  subst j
  change p.coordinate.r (i,u) (i,v) ↔ u=v
  constructor
  · intro h
    exact gramCoordinateClass_port_injective p i (Quotient.sound h)
  · intro h
    subst v
    exact p.coordinate.refl _

theorem gramOnePattern_eq (p q : GramWickPattern 1) : p=q :=
  GramWickPattern.ext ((gramOnePattern_sample_eq p).trans (gramOnePattern_sample_eq q).symm)
    ((gramOnePattern_coordinate_eq p).trans (gramOnePattern_coordinate_eq q).symm)

noncomputable def gramOneCoordinateQuotientEquiv (p : GramWickPattern 1) :
    Quotient p.coordinate ≃ Fin 2 :=
  (Quotient.congrRight (Setoid.ext_iff.mp (gramOnePattern_coordinate_eq p))).trans
    (Setoid.quotientKerEquivOfSurjective (fun c : GramCoordinateOccurrence 1 => c.2)
      (fun u => ⟨((0 : Fin 1),u),rfl⟩))

@[simp] theorem gramOneCoordinateQuotientEquiv_mk (p : GramWickPattern 1)
    (c : GramCoordinateOccurrence 1) : gramOneCoordinateQuotientEquiv p (Quotient.mk _ c)=c.2 := rfl

theorem gramOnePattern_sample_card (p : GramWickPattern 1) : Nat.card (Quotient p.sample)=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ (0 : Fin 1),?_⟩
  intro C
  induction C using Quotient.inductionOn with
  | h i => exact congrArg (Quotient.mk p.sample) (Subsingleton.elim i (0 : Fin 1))

theorem gramOnePattern_coordinate_card (p : GramWickPattern 1) : Nat.card (Quotient p.coordinate)=2 := by
  rw [Nat.card_congr (gramOneCoordinateQuotientEquiv p),Nat.card_fin]

theorem gramOnePattern_deficit (p : GramWickPattern 1) : gramDimensionDeficit p=0 := by
  unfold gramDimensionDeficit
  rw [gramOnePattern_sample_card,gramOnePattern_coordinate_card]
  norm_num

noncomputable def gramOneLoopRawPairing : GramRawPairing 1 :=
  gramCanonicalRawPairing (⊤ : Setoid (Fin 1))

noncomputable def gramOneLoopPattern : GramWickPattern 1 :=
  gramCanonicalPattern (⊤ : Setoid (Fin 1))

noncomputable def gramOneLoopPairing : GramPatternPairing gramOneLoopPattern :=
  gramCanonicalPairing (⊤ : Setoid (Fin 1))

@[simp] theorem gramOneLoopPairing_raw : gramOneLoopPairing.val=gramOneLoopRawPairing := rfl

@[simp] theorem gramOneLoopRawPairing_outgoing (u : Fin 2) :
    gramOneLoopRawPairing.val (gramOutgoingSlot (0 : Fin 1) u)=gramIncomingSlot (0 : Fin 1) u := by
  rw [gramOneLoopRawPairing,gramCanonicalRawPairing_outgoing]
  exact congrArg (fun i : Fin 1 => gramIncomingSlot i u) (Subsingleton.elim _ _)

@[simp] theorem gramOneLoopRawPairing_incoming (u : Fin 2) :
    gramOneLoopRawPairing.val (gramIncomingSlot (0 : Fin 1) u)=gramOutgoingSlot (0 : Fin 1) u := by
  rw [gramOneLoopRawPairing,gramCanonicalRawPairing_incoming]
  exact congrArg (fun i : Fin 1 => gramOutgoingSlot i u) (Subsingleton.elim _ _)

theorem gramOneLoop_minimal : gramMinimalPattern gramOneLoopPairing=gramOneLoopPattern :=
  gramMinimalPattern_canonical_eq (⊤ : Setoid (Fin 1))

noncomputable def gramOneLoopMinimalConfiguration : GramMinimalConfiguration 1 :=
  ⟨gramOneLoopPattern,gramOneLoopPairing,gramOneLoop_minimal⟩

theorem gramOneLoop_deficit : gramDimensionDeficit gramOneLoopPattern=0 :=
  gramOnePattern_deficit gramOneLoopPattern

theorem gramOneLoopGenerated_sample_card :
    Nat.card (Quotient (gramSampleSetoid gramOneLoopRawPairing))=1 := by
  change Nat.card (Quotient (gramSampleSetoid (gramCanonicalRawPairing (⊤ : Setoid (Fin 1)))))=1
  rw [gramSampleSetoid_canonical_eq]
  exact gramOnePattern_sample_card gramOneLoopPattern

theorem gramOneLoopGenerated_coordinate_card :
    Nat.card (Quotient (gramCoordinateSetoid gramOneLoopRawPairing))=2 :=
  gramOnePattern_coordinate_card gramOneLoopPattern

/-- Original coordinate-port distinctness forces the entire one-edge
pattern, and hence its actual original colored matching, uniquely. -/
theorem gramOnePatternPairing_raw_eq (p : GramWickPattern 1) (W : GramPatternPairing p) :
    W.val=gramOneLoopRawPairing := by
  have hp : p=gramOneLoopPattern := gramOnePattern_eq p gramOneLoopPattern
  subst p
  let := gramPatternPairing_subsingleton_of_zero_deficit gramOneLoopPattern
    (by decide) (gramOnePattern_deficit gramOneLoopPattern)
  change W.val=gramOneLoopPairing.val
  exact congrArg Subtype.val (Subsingleton.elim W gramOneLoopPairing)

theorem gramOneCoordinateSupport_eq_univ (p : GramWickPattern 1) (C : Quotient p.coordinate) :
    coordinateEdgeSupport p C=Finset.univ := by
  obtain ⟨i,hi⟩ := gramCoordinateSupport_nonempty p C
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  have h : j=i := Subsingleton.elim _ _
  rw [h]
  exact hi

noncomputable def gramOneLoopCleanBlock : GramIntrinsicCleanBlocks gramOneLoopPattern := by
  let p := gramOneLoopPattern
  have hne : Quotient.mk p.coordinate ((0 : Fin 1),(0 : Fin 2))≠
      Quotient.mk p.coordinate ((0 : Fin 1),(1 : Fin 2)) :=
    fun h => p.coordinate_distinct 0 (Quotient.exact h)
  refine ⟨{Quotient.mk p.coordinate (0,0),Quotient.mk p.coordinate (0,1)},Finset.card_pair hne,?_⟩
  intro C hC
  refine ⟨gramCoordinateSupport_nonempty p C,
    gramCoordinateSupport_connected_of_generated_coordinate p gramOneLoopPairing rfl C,?_,?_⟩
  · intro S
    exact gramSampleDegree_eq_zero_or_two_of_zero_deficit p gramOneLoopPairing
      (by decide) (gramOnePattern_deficit p) S C
  · intro D _
    rw [gramOneCoordinateSupport_eq_univ,gramOneCoordinateSupport_eq_univ]

theorem gramOneLoopCleanBlock_unique (B : GramIntrinsicCleanBlocks gramOneLoopPattern) :
    B=gramOneLoopCleanBlock := by
  obtain ⟨i,hi⟩ := gramIntrinsicCleanBlockEdges_nonempty gramOneLoopPattern B
  have hi0 : i=(0 : Fin 1) := Subsingleton.elim _ _
  rw [hi0] at hi
  apply Subtype.ext
  exact (gramIntrinsicCleanBlock_edge_pair gramOneLoopPattern B 0 hi).symm

theorem gramOneLoopCleanBlocks_card : Nat.card (GramIntrinsicCleanBlocks gramOneLoopPattern)=1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨gramOneLoopCleanBlock,gramOneLoopCleanBlock_unique⟩

theorem gramOneLoopDirtyCoordinates_eq_empty : gramIntrinsicDirtyCoordinateClasses gramOneLoopPattern=∅ := by
  have h := gramIntrinsicCoordinateClasses_clean_dirty_card gramOneLoopPattern
  rw [gramOneLoopCleanBlocks_card,gramOnePattern_coordinate_card] at h
  exact Finset.card_eq_zero.mp (by omega)

end EllipsoidFitting.Graph.CompressedLiftGram

end
