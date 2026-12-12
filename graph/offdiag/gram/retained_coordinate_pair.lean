import graph.offdiag.gram.actual.unit_raw_rebuild
import graph.offdiag.gram.physical_boundary_mates
import graph.offdiag.gram.mate.endpoint_pair_kernel
import graph.offdiag.gram.core.path

/-!
# Retained coordinate pair

This module collects the following parts, each in its own section:

- `aligned_erasure_pair`: The genuine retained raw pair in the original chronological chart
- `retained_coordinate_pair`: Retained declared coordinate twins after genuine unit erasure
-/

/-! ## `aligned_erasure_pair` -/

section

/-! # The genuine retained raw pair in the original chronological chart

The side array is derived as the complement of the actual erased-unit
boundary at X. Actual no-backtracking supplies the equal-gap condition.
Its literal old endpoint image and original W mates then prove the exact
restricted-raw crossing law. The constructed pair's layout and sides are
proved to be the original nonwrapping chart, without oldclean assumptions.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance alignedErasureQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

@[simp] theorem gramCorePathSidePerm_one_twice (s : Fin 2) :
    gramCorePathSidePerm (gramCorePathSidePerm s 1) 1=s := by
  fin_cases s <;> simp [gramCorePathSidePerm_one]

private theorem erasureLayout_ext {k : ℕ} (L K : FiniteDoubleGap.Layout k)
    (hl : L.leftGap=K.leftGap) (hr : L.rightGap=K.rightGap) : L=K := by
  cases L
  cases K
  cases hl
  cases hr
  rfl

namespace GramAlignedErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
include L p W hmin B N hne X hneighbors hN A

/-- These are precisely the opposite genuine X endpoints in old coordinates. -/
theorem endpoint_image (j : Fin 2) :
    gramCorePathOldEndpoint L
      (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) j)=
      gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv L (.inr j),
        gramCorePathFreshBoundarySide L p W N hN X A j) := by
  have hh := gramCorePathChartEndpoint_image L (gramCorePathRetainedSide L p W N hN X A)
    (gramCorePathRetainedSide_equal_gap L p W hmin B N hne X hneighbors hN A) j
  simpa only [gramCorePathRetainedSide,gramCorePathSidePerm_one_twice] using hh

/-- Original-to-restricted slot transport proves the actual crossing law. -/
theorem endpoint_mate (j u : Fin 2) :
    gramSlotEndpoint ((gramCorePathRestrictedOldRaw L p W N hN).val
      (gramEndpointSlot (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) j) u))=
      gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A)
        (if j=0 then 1 else 0) := by
  apply (gramCorePathOldEndpoint L).injective
  have hs : gramCorePathOldSlot L
      (gramEndpointSlot (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) j) u)=
      gramEndpointSlot (gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv L (.inr j),
        gramCorePathFreshBoundarySide L p W N hN X A j)) u := by
    rw [gramCorePathOldEndpoint_slot,endpoint_image L p W hmin B N hne X hneighbors hN A j]
  have hh := congrArg gramSlotEndpoint (gramCorePathRestrictedOldRaw_mates L p W N hN
    (gramEndpointSlot (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) j) u))
  rw [hs,gramTwoCleanNeighbors_physical_opposite_mate L p W hmin B N hne X hneighbors hN A j u,
    gramCorePathOldSlot_endpoint_any] at hh
  exact hh.symm.trans (endpoint_image L p W hmin B N hne X hneighbors hN A _).symm

noncomputable def pair : GramMateEndpointPair (gramCorePathRestrictedOldRaw L p W N hN) where
  endpoint := gramCorePathChartEndpointEmbedding L (gramCorePathRetainedSide L p W N hN X A)
    (gramCorePathRetainedSide_equal_gap L p W hmin B N hne X hneighbors hN A)
  ordered := gramCorePathChartEndpoint_ordered L (gramCorePathRetainedSide L p W N hN X A)
    (gramCorePathRetainedSide_equal_gap L p W hmin B N hne X hneighbors hN A)
  mate_endpoint := endpoint_mate L p W hmin B N hne X hneighbors hN A

/-- The actual sorted old pair uses the original erased-edge layout. -/
theorem pair_layout : (pair L p W hmin B N hne X hneighbors hN A).layout=L := by
  apply erasureLayout_ext
  · change gramSampleEndpointIndex
      (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) 0)=L.leftGap
    exact gramCorePathChartEndpoint_index L _ 0
  · change gramSampleEndpointIndex
      (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) 1)=L.rightGap
    exact gramCorePathChartEndpoint_index L _ 1

theorem pair_side : (pair L p W hmin B N hne X hneighbors hN A).side=
    gramCorePathRetainedSide L p W N hN X A := by
  funext j
  change (gramCorePathChartEndpoint L (gramCorePathRetainedSide L p W N hN X A) j).2=_
  exact gramCorePathChartEndpoint_side L _ j

/-- Exact generated sample quotient in the aligned insertion chart. -/
noncomputable def sampleQuotientEquiv (π : Equiv.Perm (Fin 2)) :
    Quotient (gramSampleSetoid (gramCorePathInsert L (gramCorePathRetainedSide L p W N hN X A) π
      (gramCorePathRestrictedOldRaw L p W N hN))) ≃
      Quotient (gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN))⊕Unit := by
  have hL := pair_layout L p W hmin B N hne X hneighbors hN A
  have hs := pair_side L p W hmin B N hne X hneighbors hN A
  simpa only [hL,hs] using (pair L p W hmin B N hne X hneighbors hN A).sampleQuotientEquiv π

end GramAlignedErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `retained_coordinate_pair` -/

section

/-! # Retained declared coordinate twins after genuine unit erasure

Original retained twin classes embed in the actual proper old generated
coordinate kernel. Their two-element pair and exact literal common support
survive, although the old sample degree may become four. No old sample
regularity, connectedness or intrinsic-clean predicate is concluded.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance retainedPairQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Exact reflection of the old coordinate relation for any raw insertion. -/
theorem gramCorePathOldCoordinate_relation_iff {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) (P : GramRawPairing k)
    (a b : GramCoordinateOccurrence k) :
    (gramCoordinateSetoid (gramCorePathInsert L s π P)).r
      (gramCorePathOldCoordinate L a) (gramCorePathOldCoordinate L b) ↔
        (gramCoordinateSetoid P).r a b := by
  let E := gramCorePathCoordinateQuotientEquiv L s π P
  constructor
  · intro h
    have hh := congrArg E (Quotient.sound h)
    rw [gramCorePathCoordinateQuotientEquiv_old,gramCorePathCoordinateQuotientEquiv_old] at hh
    exact Quotient.exact (Sum.inl.inj hh)
  · intro h
    apply Quotient.exact
    apply E.injective
    rw [gramCorePathCoordinateQuotientEquiv_old,gramCorePathCoordinateQuotientEquiv_old]
    exact congrArg Sum.inl (Quotient.sound h)

namespace GramRetainedCoordinatePair
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (N : GramIntrinsicCleanBlocks p)
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (X : Quotient p.sample) (A : GramCorePathBoundary p N X)
include L p W hmin N hN X A

/-- The actual old coordinate kernel is the full pulled-back relation,
not merely a refinement supplied by an envelope. -/
theorem relation_iff (a b : GramCoordinateOccurrence k) :
    (gramCorePathRestrictedOldPattern L p W N hN).coordinate.r a b ↔
      p.coordinate.r (gramCorePathOldCoordinate L a) (gramCorePathOldCoordinate L b) := by
  constructor
  · exact fun h => gramCorePathRestrictedOldCoordinateSetoid_le L p W N hN h
  · intro h
    have hc : p.coordinate=gramCoordinateSetoid W.val := congrArg GramWickPattern.coordinate hmin.symm
    rw [hc,gramActualUnitRaw_rebuild_retained L p W N hN X A] at h
    exact (gramCorePathOldCoordinate_relation_iff L (gramCorePathRetainedSide L p W N hN X A)
      (gramCorePathFreshPermutation L p W N hN X A) (gramCorePathRestrictedOldRaw L p W N hN) a b).mp h

noncomputable def coordinateEmbedding :
    Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate ↪ Quotient p.coordinate where
  toFun := Quotient.map (gramCorePathOldCoordinate L)
    (fun _ _ h => (relation_iff L p W hmin N hN X A _ _).mp h)
  inj' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        intro h
        apply Quotient.sound
        apply (relation_iff L p W hmin N hN X A a b).mpr
        exact Quotient.exact h

@[simp] theorem coordinateEmbedding_mk (c : GramCoordinateOccurrence k) :
    coordinateEmbedding L p W hmin N hN X A
      (Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate c)=
        Quotient.mk p.coordinate (gramCorePathOldCoordinate L c) := rfl

/-- A literal retained class pair is stored, rather than recomputing an
intrinsic-clean predicate on the contracted sample classes. -/
noncomputable def classes (B : GramIntrinsicCleanBlocks p) :
    Finset (Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate) :=
  Finset.univ.filter (fun C => coordinateEmbedding L p W hmin N hN X A C∈B.val)

theorem mem_classes (B : GramIntrinsicCleanBlocks p)
    (C : Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate) :
    C∈classes L p W hmin N hN X A B ↔ coordinateEmbedding L p W hmin N hN X A C∈B.val := by
  simp only [classes,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem original_class_mem_iff (B : GramIntrinsicCleanBlocks p)
    (e : Fin (k+2)) (u : Fin 2) :
    Quotient.mk p.coordinate (e,u)∈B.val ↔ e∈gramIntrinsicCleanBlockEdges p B := by
  constructor
  · intro h
    rw [gramIntrinsicCleanBlockEdges_eq_support p B _ h]
    exact (mem_coordinateEdgeSupport_iff_exists p _ e).mpr ⟨u,rfl⟩
  · intro h
    rw [←gramIntrinsicCleanBlock_edge_pair p B e h]
    fin_cases u
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Exact support membership at either old literal coordinate port. -/
theorem class_mem_iff (B : GramIntrinsicCleanBlocks p) (e : Fin k) (u : Fin 2) :
    Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate (e,u)∈
      classes L p W hmin N hN X A B ↔
        FiniteDoubleGap.old L e∈gramIntrinsicCleanBlockEdges p B := by
  rw [mem_classes,coordinateEmbedding_mk]
  exact original_class_mem_iff L p W hmin N hN X A B _ u

/-- At every retained occurrence, the declared pair fills both ports. -/
theorem classes_eq_pair (B : GramIntrinsicCleanBlocks p) (e : Fin k)
    (he : FiniteDoubleGap.old L e∈gramIntrinsicCleanBlockEdges p B) :
    classes L p W hmin N hN X A B=
      {Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate (e,0),
       Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate (e,1)} := by
  let E := coordinateEmbedding L p W hmin N hN X A
  have hp := gramIntrinsicCleanBlock_edge_pair p B (FiniteDoubleGap.old L e) he
  have h0 : E (Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate (e,0))=
    Quotient.mk p.coordinate (FiniteDoubleGap.old L e,0) := rfl
  have h1 : E (Quotient.mk (gramCorePathRestrictedOldPattern L p W N hN).coordinate (e,1))=
    Quotient.mk p.coordinate (FiniteDoubleGap.old L e,1) := rfl
  ext C
  rw [mem_classes,←hp]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h|h)
    · exact Or.inl (E.injective (h.trans h0.symm))
    · exact Or.inr (E.injective (h.trans h1.symm))
  · rintro (h|h)
    · exact Or.inl ((congrArg E h).trans h0)
    · exact Or.inr ((congrArg E h).trans h1)

private theorem retained_edge_exists (B : GramIntrinsicCleanBlocks p) (hne : B≠N) :
    ∃e : Fin k,FiniteDoubleGap.old L e∈gramIntrinsicCleanBlockEdges p B := by
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty p B
  have hnot : e∉gramIntrinsicCleanBlockEdges p N := fun hn =>
    (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p B N hne)) he hn
  obtain ⟨a,ha⟩ := (FiniteDoubleGap.edgeEquiv L).surjective e
  cases a with
  | inl a =>
    refine ⟨a,?_⟩
    have hh : FiniteDoubleGap.old L a=e := by
      simpa only [FiniteDoubleGap.edgeEquiv_old] using ha
    simpa only [hh] using he
  | inr j =>
    have hj : FiniteDoubleGap.edgeEquiv L (.inr j)∈gramIntrinsicCleanBlockEdges p N := by
      rw [hN]
      fin_cases j
      · change FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))∈
          ({FiniteDoubleGap.left L,FiniteDoubleGap.right L} : Finset (Fin (k+2)))
        rw [FiniteDoubleGap.edgeEquiv_left]
        exact Finset.mem_insert_self _ _
      · change FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2))∈
          ({FiniteDoubleGap.left L,FiniteDoubleGap.right L} : Finset (Fin (k+2)))
        rw [FiniteDoubleGap.edgeEquiv_right]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact False.elim (hnot (ha ▸ hj))

/-- Every retained original twin remains a genuine two-class annotation,
even when its old sample degree is four. -/
theorem classes_card (B : GramIntrinsicCleanBlocks p) (hne : B≠N) :
    (classes L p W hmin N hN X A B).card=2 := by
  obtain ⟨e,he⟩ := retained_edge_exists L p W hmin N hN X A B hne
  rw [classes_eq_pair L p W hmin N hN X A B e he]
  apply Finset.card_pair
  intro h
  exact (gramCorePathRestrictedOldPattern L p W N hN).coordinate_distinct e (Quotient.exact h)

/-- The common declared support is the literal old preimage of B.edges. -/
theorem support_eq (B : GramIntrinsicCleanBlocks p) (C : Quotient (gramCorePathRestrictedOldPattern L p W N hN).coordinate)
    (hC : C∈classes L p W hmin N hN X A B) :
    coordinateEdgeSupport (gramCorePathRestrictedOldPattern L p W N hN) C=
      Finset.univ.filter (fun e : Fin k => FiniteDoubleGap.old L e∈gramIntrinsicCleanBlockEdges p B) := by
  ext e
  rw [mem_coordinateEdgeSupport_iff_exists]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,hu⟩
    apply (class_mem_iff L p W hmin N hN X A B e u).mp
    rw [hu]
    exact hC
  · intro he
    have hh := hC
    rw [classes_eq_pair L p W hmin N hN X A B e he] at hh
    rcases Finset.mem_insert.mp hh with h0|h1
    · exact ⟨0,h0.symm⟩
    · exact ⟨1,(Finset.mem_singleton.mp h1).symm⟩

/-- Distinct retained annotations cannot acquire a common old class. -/
theorem classes_disjoint (B D : GramIntrinsicCleanBlocks p) (hne : B≠D) :
    Disjoint (classes L p W hmin N hN X A B) (classes L p W hmin N hN X A D) := by
  apply Finset.disjoint_left.mpr
  intro C hB hD
  exact hne (gramIntrinsicCleanBlock_eq_of_common_class p B D _
    ((mem_classes L p W hmin N hN X A B C).mp hB)
    ((mem_classes L p W hmin N hN X A D C).mp hD))

end GramRetainedCoordinatePair
end EllipsoidFitting.Graph.CompressedLiftGram

end
