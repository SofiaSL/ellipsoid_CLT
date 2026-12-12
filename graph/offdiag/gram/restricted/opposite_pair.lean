import graph.offdiag.gram.core.path_sample_relations
import graph.offdiag.gram.core.path
import graph.offdiag.gram.physical_boundary_mates
import graph.offdiag.gram.two.clean_neighbor
import graph.offdiag.gram.mate.endpoint_pair

/-!
# Opposite pair

This module collects the following parts, each in its own section:

- `old_pattern`: A genuine proper generated old pattern after clean-unit erasure
- `opposite_pair`: Actual retained raw endpoint pair after erasing a clean unit
-/

/-! ## `old_pattern` -/

section

/-! # A genuine proper generated old pattern after clean-unit erasure

The auxiliary envelope has the universal sample relation and the literal
pullback of the original proper coordinate relation. Exact old-slot mate
restriction preserves this coordinate relation. Its actual generated
minimum therefore supplies the old proper pattern and pairing, without
assuming an old clean block or any desired sample-kernel identity.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- This envelope is used only to certify actual coordinate distinctness;
its universal sample relation makes no claim about generated old samples. -/
def gramCorePathRestrictedOldEnvelope {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) : GramWickPattern k where
  sample := ⊤
  coordinate := Setoid.comap (gramCorePathOldCoordinate L) p.coordinate
  coordinate_distinct e h := by
    change p.coordinate.r (FiniteDoubleGap.old L e,0) (FiniteDoubleGap.old L e,1) at h
    exact p.coordinate_distinct (FiniteDoubleGap.old L e) h

@[simp] theorem gramCorePathRestrictedOldEnvelope_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) :
    (gramCorePathRestrictedOldEnvelope L p).sample=⊤ := rfl

@[simp] theorem gramCorePathRestrictedOldEnvelope_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) :
    (gramCorePathRestrictedOldEnvelope L p).coordinate=
      Setoid.comap (gramCorePathOldCoordinate L) p.coordinate := rfl

/-- The original restricted raw pairing preserves the actual inherited
coordinate relation. Sample preservation in the envelope is automatic. -/
noncomputable def gramCorePathRestrictedOldEnvelopePairing {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramPatternPairing (gramCorePathRestrictedOldEnvelope L p) := by
  refine ⟨gramCorePathRestrictedOldRaw L p W N hN,?_⟩
  intro x
  apply Prod.ext
  · apply Quotient.sound
    change (⊤ : Setoid (Fin k)).r _ _
    trivial
  · apply Quotient.sound
    change p.coordinate.r
      (gramCorePathOldCoordinate L (gramFactorCoordinate ((gramCorePathRestrictedOldRaw L p W N hN).val x).1))
      (gramCorePathOldCoordinate L (gramFactorCoordinate x.1))
    have hh := congrArg Prod.snd (W.property (gramCorePathOldSlot L x))
    change Quotient.mk p.coordinate (gramFactorCoordinate (W.val.val (gramCorePathOldSlot L x)).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate (gramCorePathOldSlot L x).1) at hh
    rw [gramCorePathRestrictedOldRaw_mates L p W N hN x,
      gramCorePathOldSlot_coordinate,gramCorePathOldSlot_coordinate] at hh
    exact Quotient.exact hh

@[simp] theorem gramCorePathRestrictedOldEnvelopePairing_val {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN).val=gramCorePathRestrictedOldRaw L p W N hN := rfl

/-- This is the true generated old pattern, rather than the sample envelope. -/
noncomputable def gramCorePathRestrictedOldPattern {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramWickPattern k :=
  gramMinimalPattern (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

noncomputable def gramCorePathRestrictedOldPairing {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    GramPatternPairing (gramCorePathRestrictedOldPattern L p W N hN) :=
  gramMinimalPairing (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

@[simp] theorem gramCorePathRestrictedOldPattern_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPattern L p W N hN).sample=
      gramSampleSetoid (gramCorePathRestrictedOldRaw L p W N hN) := rfl

@[simp] theorem gramCorePathRestrictedOldPattern_coordinate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPattern L p W N hN).coordinate=
      gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN) := rfl

@[simp] theorem gramCorePathRestrictedOldPairing_val {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramCorePathRestrictedOldPairing L p W N hN).val=gramCorePathRestrictedOldRaw L p W N hN := rfl

theorem gramCorePathRestrictedOldCoordinateSetoid_le {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN)≤
      Setoid.comap (gramCorePathOldCoordinate L) p.coordinate :=
  gramCoordinateSetoid_le (gramCorePathRestrictedOldEnvelopePairing L p W N hN)

/-- Old coordinate distinctness is a derived property of the actual raw
restriction, independent of whether its old support is intrinsically clean. -/
theorem gramCorePathRestrictedOld_coordinate_distinct {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (e : Fin k) :
    ¬(gramCoordinateSetoid (gramCorePathRestrictedOldRaw L p W N hN)).r (e,0) (e,1) :=
  (gramCorePathRestrictedOldPattern L p W N hN).coordinate_distinct e

theorem gramCorePathRestrictedOldPattern_minimal {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    gramMinimalPattern (gramCorePathRestrictedOldPairing L p W N hN)=
      gramCorePathRestrictedOldPattern L p W N hN := by
  apply GramWickPattern.ext <;> rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `opposite_pair` -/

section

/-! # Actual retained raw endpoint pair after erasing a clean unit

The opposite global endpoints are retained because the two original clean
supports are disjoint. Original Wick mates cross them. Exact old-slot
restriction transports this law to the old raw pairing, which need not
have an intrinsic clean support at the merged sample. Sorting only these
two literal endpoints constructs an actual raw endpoint-pair boundary.
No equality of its forward layout/side is asserted here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance restrictedOppositePairQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private def crossingPairEmbedding {k : ℕ} (a b : GramSampleEndpoint k) (hab : a≠b) :
    Fin 2↪GramSampleEndpoint k where
  toFun j := if j=0 then a else b
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab h)
    · exact False.elim (hab h.symm)
    · rfl

private theorem crossingPairEmbedding_range {k : ℕ} (a b : GramSampleEndpoint k)
    (hab : a≠b) (c : GramSampleEndpoint k) :
    (∃j,crossingPairEmbedding a b hab j=c) ↔ c=a ∨ c=b := by
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private def orderedCrossingPair {k : ℕ} (P : GramRawPairing k)
    (a b : GramSampleEndpoint k) (hab : a≠b)
    (horder : gramCorePathEndpointKey a< gramCorePathEndpointKey b)
    (ha : ∀u : Fin 2,gramSlotEndpoint (P.val (gramEndpointSlot a u))=b)
    (hb : ∀u : Fin 2,gramSlotEndpoint (P.val (gramEndpointSlot b u))=a) :
    GramMateEndpointPair P where
  endpoint := crossingPairEmbedding a b hab
  ordered := horder
  mate_endpoint j u := by
    fin_cases j
    · exact ha u
    · exact hb u

private theorem exists_sortedCrossingPair {k : ℕ} (P : GramRawPairing k)
    (a b : GramSampleEndpoint k) (hab : a≠b)
    (ha : ∀u : Fin 2,gramSlotEndpoint (P.val (gramEndpointSlot a u))=b)
    (hb : ∀u : Fin 2,gramSlotEndpoint (P.val (gramEndpointSlot b u))=a) :
    ∃E : GramMateEndpointPair P,∀c,E.Selected c ↔ c=a ∨ c=b := by
  have hkey : gramCorePathEndpointKey a≠gramCorePathEndpointKey b :=
    fun h => hab (gramCorePathEndpointKey_injective h)
  by_cases ho : gramCorePathEndpointKey a< gramCorePathEndpointKey b
  · refine ⟨orderedCrossingPair P a b hab ho ha hb,?_⟩
    intro c
    change (∃j,crossingPairEmbedding a b hab j=c) ↔ c=a ∨ c=b
    exact crossingPairEmbedding_range a b hab c
  · have ho' : gramCorePathEndpointKey b< gramCorePathEndpointKey a := by omega
    refine ⟨orderedCrossingPair P b a hab.symm ho' hb ha,?_⟩
    intro c
    change (∃j,crossingPairEmbedding b a hab.symm j=c) ↔ c=a ∨ c=b
    simpa only [or_comm] using crossingPairEmbedding_range b a hab.symm c

namespace GramTwoCleanNeighborErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) {p : GramWickPattern (k+2)}
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)

include L W hmin B N hne X hneighbors hN A

/-- The genuinely opposite B endpoints are outside both erased N edges. -/
theorem oldEndpoint_exists (j : Fin 2) :
    ∃a : GramSampleEndpoint k,
      gramCorePathOldEndpoint L a=gramOppositeEndpoint (A.endpoint j) := by
  have he := gramTwoCleanNeighbors_opposite_mem p W hmin B N hne X hneighbors (A.endpoint j)
    (A.member j).1 (A.member j).2
  have hn : (gramOppositeEndpoint (A.endpoint j)).1∉gramIntrinsicCleanBlockEdges p N :=
    fun hh => (Finset.disjoint_left.mp (gramIntrinsicCleanBlockEdges_disjoint p B N hne)) he hh
  apply gramCorePathOldEndpoint_preimage_exists L
  · intro h
    apply hn
    rw [hN,h]
    exact Finset.mem_insert_self _ _
  · intro h
    apply hn
    rw [hN,h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

noncomputable def oldEndpoint (j : Fin 2) : GramSampleEndpoint k :=
  Classical.choose (oldEndpoint_exists L W hmin B N hne X hneighbors hN A j)

theorem oldEndpoint_spec (j : Fin 2) :
    gramCorePathOldEndpoint L (oldEndpoint L W hmin B N hne X hneighbors hN A j)=
      gramOppositeEndpoint (A.endpoint j) :=
  Classical.choose_spec (oldEndpoint_exists L W hmin B N hne X hneighbors hN A j)

noncomputable def oldEndpointEmbedding : Fin 2↪GramSampleEndpoint k where
  toFun := oldEndpoint L W hmin B N hne X hneighbors hN A
  inj' := by
    intro i j h
    have hh := congrArg (gramCorePathOldEndpoint L) h
    rw [oldEndpoint_spec,oldEndpoint_spec] at hh
    exact A.endpoint.injective ((gramOppositeEndpointEquiv (k+2)).injective hh)

/-- Exact original-to-restricted mate transport supplies the crossing law;
the old generated support is never required to be intrinsically clean. -/
theorem oldEndpoint_mate (j u : Fin 2) :
    gramSlotEndpoint ((gramCorePathRestrictedOldRaw L p W N hN).val
      (gramEndpointSlot (oldEndpoint L W hmin B N hne X hneighbors hN A j) u))=
        oldEndpoint L W hmin B N hne X hneighbors hN A (if j=0 then 1 else 0) := by
  apply (gramCorePathOldEndpoint L).injective
  have hs : gramCorePathOldSlot L
      (gramEndpointSlot (oldEndpoint L W hmin B N hne X hneighbors hN A j) u)=
      gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u := by
    rw [gramCorePathOldEndpoint_slot,oldEndpoint_spec]
  have hh := congrArg gramSlotEndpoint (gramCorePathRestrictedOldRaw_mates L p W N hN
    (gramEndpointSlot (oldEndpoint L W hmin B N hne X hneighbors hN A j) u))
  rw [hs,gramTwoCleanNeighbors_opposite_mate_endpoint p W hmin B N hne X hneighbors A,
    gramCorePathOldSlot_endpoint_any] at hh
  exact hh.symm.trans (oldEndpoint_spec L W hmin B N hne X hneighbors hN A _).symm

theorem exists_pair :
    ∃E : GramMateEndpointPair (gramCorePathRestrictedOldRaw L p W N hN),
      ∀a,E.Selected a ↔
        a=oldEndpoint L W hmin B N hne X hneighbors hN A 0 ∨
        a=oldEndpoint L W hmin B N hne X hneighbors hN A 1 := by
  have hne' : oldEndpoint L W hmin B N hne X hneighbors hN A 0≠
      oldEndpoint L W hmin B N hne X hneighbors hN A 1 := by
    intro h
    have hh := (oldEndpointEmbedding L W hmin B N hne X hneighbors hN A).injective h
    norm_num at hh
  apply exists_sortedCrossingPair _ _ _ hne'
  · intro u
    simpa only [ite_true] using oldEndpoint_mate L W hmin B N hne X hneighbors hN A 0 u
  · intro u
    simpa only [one_ne_zero,ite_false] using oldEndpoint_mate L W hmin B N hne X hneighbors hN A 1 u

noncomputable def pair : GramMateEndpointPair (gramCorePathRestrictedOldRaw L p W N hN) :=
  Classical.choose (exists_pair L W hmin B N hne X hneighbors hN A)

/-- Exact selected literal endpoints of the constructed sorted old pair. -/
theorem pair_selected_iff (a : GramSampleEndpoint k) :
    (pair L W hmin B N hne X hneighbors hN A).Selected a ↔
      gramCorePathOldEndpoint L a=gramOppositeEndpoint (A.endpoint 0) ∨
      gramCorePathOldEndpoint L a=gramOppositeEndpoint (A.endpoint 1) := by
  change (Classical.choose (exists_pair L W hmin B N hne X hneighbors hN A)).Selected a ↔ _
  rw [Classical.choose_spec (exists_pair L W hmin B N hne X hneighbors hN A) a]
  constructor
  · rintro (rfl|rfl)
    · exact Or.inl (oldEndpoint_spec L W hmin B N hne X hneighbors hN A 0)
    · exact Or.inr (oldEndpoint_spec L W hmin B N hne X hneighbors hN A 1)
  · rintro (h|h)
    · left
      exact (gramCorePathOldEndpoint L).injective
        (h.trans (oldEndpoint_spec L W hmin B N hne X hneighbors hN A 0).symm)
    · right
      exact (gramCorePathOldEndpoint L).injective
        (h.trans (oldEndpoint_spec L W hmin B N hne X hneighbors hN A 1).symm)

end GramTwoCleanNeighborErasure

/-- Actual generated specialization constructs the retained raw pair. No
old clean support, minimum equality or crossing premise is supplied. -/
noncomputable def gramGeneratedRestrictedOppositePair {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N=
      {FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary (gramMinimalPattern W) N X) :
    GramMateEndpointPair (gramCorePathRestrictedOldRaw L (gramMinimalPattern W) (gramMinimalPairing W) N hN) :=
  GramTwoCleanNeighborErasure.pair L (gramMinimalPairing W) rfl B N hne X hneighbors hN A

end EllipsoidFitting.Graph.CompressedLiftGram

end
