import graph.offdiag.gram.clean.two_edge_permutation_independent
import graph.offdiag.gram.clean.sample_leaf_singleton

/-!
# Clean neighbor

This module collects the following parts, each in its own section:

- `clean_neighbor_corners`: Genuine chronological corners at a sample with two clean neighbors
- `clean_neighbor_endpoints`: Actual opposite-endpoint fibers at a two-clean-neighbor sample
-/

/-! ## `clean_neighbor_corners` -/

section

/-! # Genuine chronological corners at a sample with two clean neighbors

The full intrinsic incidence neighbor set is used. Every original endpoint
belongs to one of its two actual clean neighbors. A same-block turn would
isolate the generated sample and force degree one, so every corner crosses
the two blocks. No retained/erased old clean support is inferred.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance twoCleanNeighborQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- Full neighbors classify every original endpoint at this sample. -/
theorem gramTwoCleanNeighbors_endpoint_mem {k : ℕ} (p : GramWickPattern k)
    (B N : GramIntrinsicCleanBlocks p) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (a : GramSampleEndpoint k) (ha : gramSampleEndpointClass p a=X) :
    a.1∈gramIntrinsicCleanBlockEdges p B ∨ a.1∈gramIntrinsicCleanBlockEdges p N := by
  classical
  let b := gramIntrinsicDamagedBlockOfEdge p a.1
  have he : a.1∈gramIntrinsicDamagedBlockEdges p b := gramIntrinsicDamagedBlockOfEdge_mem p a.1
  have hactive : X∈gramIntrinsicDamagedBlockSamples p b := by
    change X∈gramActiveSamples p (gramIntrinsicDamagedBlockEdges p b)
    rw [←ha]
    exact gramSampleEndpointClass_mem_active p _ a he
  have hb : (Sum.inr b : GramIntrinsicDamagedVertex p)∈
      (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) :=
    (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p) (.inl X) (.inr b)).mpr
      (show (gramIntrinsicDamagedGraph p).Adj (.inl X) (.inr b) from hactive)
  rw [hneighbors] at hb
  rcases Finset.mem_insert.mp hb with hb|hb
  · have hb' : b=Sum.inl B := Sum.inr.inj hb
    left
    simpa only [hb',gramIntrinsicDamagedBlockEdges] using he
  · have hb' : b=Sum.inl N := Sum.inr.inj (Finset.mem_singleton.mp hb)
    right
    simpa only [hb',gramIntrinsicDamagedBlockEdges] using he

/-- In a generated minimum, a genuine two-neighbor sample has no clean
backtracking chronological corner. The full neighbor premise is essential. -/
theorem gramTwoCleanNeighbors_corner {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (i : Fin k) (hi : Quotient.mk p.sample i=X) :
    (i∈gramIntrinsicCleanBlockEdges p B ∧ gramPrevIndex i∈gramIntrinsicCleanBlockEdges p N) ∨
      (i∈gramIntrinsicCleanBlockEdges p N ∧ gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B) := by
  classical
  have hvne : (Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex p)≠Sum.inr (Sum.inl N) :=
    fun h => hne (Sum.inl.inj (Sum.inr.inj h))
  have hdegree : (gramIntrinsicDamagedGraph p).degree (.inl X)=2 := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree,hneighbors,Finset.card_pair hvne]
  have hout := gramTwoCleanNeighbors_endpoint_mem p B N X hneighbors (i,0)
    (by simpa only [gramSampleEndpointClass_index,gramSampleEndpointIndex,Fin.isValue,ite_true] using hi)
  have hin := gramTwoCleanNeighbors_endpoint_mem p B N X hneighbors (gramPrevIndex i,1)
    (by simpa [gramSampleEndpointClass_index,gramSampleEndpointIndex] using hi)
  rcases hout with hout|hout
  · rcases hin with hin|hin
    · have hd := gramIntrinsicCleanBlock_backtrack_sample_degree_one p W hmin i B hout hin
      rw [hi,hdegree] at hd
      omega
    · exact Or.inl ⟨hout,hin⟩
  · rcases hin with hin|hin
    · exact Or.inr ⟨hout,hin⟩
    · have hd := gramIntrinsicCleanBlock_backtrack_sample_degree_one p W hmin i N hout hin
      rw [hi,hdegree] at hd
      omega

/-- The public generated-pairing specialization supplies minimality by
construction; no equality with a chosen sample kernel is assumed. -/
theorem gramGeneratedTwoCleanNeighbors_corner {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (i : Fin k) (hi : Quotient.mk (gramMinimalPattern W).sample i=X) :
    (i∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B ∧
      gramPrevIndex i∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N) ∨
    (i∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) N ∧
      gramPrevIndex i∈gramIntrinsicCleanBlockEdges (gramMinimalPattern W) B) :=
  gramTwoCleanNeighbors_corner (gramMinimalPattern W) (gramMinimalPairing W) rfl B N hne X hneighbors i hi

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_neighbor_endpoints` -/

section

/-! # Actual opposite-endpoint fibers at a two-clean-neighbor sample

Opposite chronological endpoints preserve the literal sample position.
The genuine corner theorem restricts this involution to a bijection
between the two clean incidence fibers. Original Wick mates cross the
opposite selected endpoints; no old clean block or crossing law is given.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance twoCleanEndpointQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The other endpoint occurrence at the same literal sample position. -/
noncomputable def gramOppositeEndpoint {k : ℕ} (a : GramSampleEndpoint k) : GramSampleEndpoint k :=
  if a.2=0 then (gramPrevIndex a.1,1) else (nextIndex a.1,0)

@[simp] theorem gramOppositeEndpoint_outgoing {k : ℕ} (e : Fin k) :
    gramOppositeEndpoint (e,0)=(gramPrevIndex e,1) := by
  simp [gramOppositeEndpoint]

@[simp] theorem gramOppositeEndpoint_incoming {k : ℕ} (e : Fin k) :
    gramOppositeEndpoint (e,1)=(nextIndex e,0) := by
  simp [gramOppositeEndpoint]

@[simp] theorem gramOppositeEndpoint_involutive {k : ℕ} :
    Function.Involutive (gramOppositeEndpoint : GramSampleEndpoint k→ GramSampleEndpoint k) := by
  rintro ⟨e,s⟩
  fin_cases s <;> simp [gramOppositeEndpoint]

@[simp] theorem gramOppositeEndpoint_index {k : ℕ} (a : GramSampleEndpoint k) :
    gramSampleEndpointIndex (gramOppositeEndpoint a)=gramSampleEndpointIndex a := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> simp [gramOppositeEndpoint,gramSampleEndpointIndex]

@[simp] theorem gramOppositeEndpoint_sample_class {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) :
    gramSampleEndpointClass p (gramOppositeEndpoint a)=gramSampleEndpointClass p a := by
  rw [gramSampleEndpointClass_index,gramSampleEndpointClass_index,gramOppositeEndpoint_index]

noncomputable def gramOppositeEndpointEquiv (k : ℕ) : GramSampleEndpoint k≃GramSampleEndpoint k where
  toFun := gramOppositeEndpoint
  invFun := gramOppositeEndpoint
  left_inv := gramOppositeEndpoint_involutive
  right_inv := gramOppositeEndpoint_involutive

/-- The opposite endpoint of an N incidence is genuinely a B incidence. -/
theorem gramTwoCleanNeighbors_opposite_mem {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (a : GramSampleEndpoint k) (he : a.1∈gramIntrinsicCleanBlockEdges p N)
    (ha : gramSampleEndpointClass p a=X) :
    (gramOppositeEndpoint a).1∈gramIntrinsicCleanBlockEdges p B := by
  have hd := gramIntrinsicCleanBlockEdges_disjoint p B N hne
  rcases a with ⟨e,s⟩
  fin_cases s
  · change gramSampleEndpointClass p (e,(0 : Fin 2))=X at ha
    change (gramOppositeEndpoint (e,(0 : Fin 2))).1∈gramIntrinsicCleanBlockEdges p B
    have hi : Quotient.mk p.sample e=X := by
      simpa [gramSampleEndpointClass] using ha
    rcases gramTwoCleanNeighbors_corner p W hmin B N hne X hneighbors e hi with h|h
    · exact False.elim ((Finset.disjoint_left.mp hd) h.1 he)
    · simpa only [gramOppositeEndpoint_outgoing] using h.2
  · change gramSampleEndpointClass p (e,(1 : Fin 2))=X at ha
    change (gramOppositeEndpoint (e,(1 : Fin 2))).1∈gramIntrinsicCleanBlockEdges p B
    have hi : Quotient.mk p.sample (nextIndex e)=X := by
      simpa [gramSampleEndpointClass] using ha
    rcases gramTwoCleanNeighbors_corner p W hmin B N hne X hneighbors (nextIndex e) hi with h|h
    · simpa only [gramOppositeEndpoint_incoming] using h.1
    · have hh : e∈gramIntrinsicCleanBlockEdges p B := by simpa using h.2
      exact False.elim ((Finset.disjoint_left.mp hd) hh he)

/-- Both actual clean incidence fibers have precisely two endpoints,
using their genuine presence in the full neighbor set. -/
theorem gramTwoCleanNeighbors_endpointFibers_card {k : ℕ} (p : GramWickPattern k)
    (B N : GramIntrinsicCleanBlocks p) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    (gramCorePathBoundaryFiber p B X).card=2 ∧ (gramCorePathBoundaryFiber p N X).card=2 := by
  have hB : X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) := by
    have hm : (Sum.inr (Sum.inl B) : GramIntrinsicDamagedVertex p)∈
        (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
      rw [hneighbors]
      exact Finset.mem_insert_self _ _
    have hh := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p)
      (.inl X) (.inr (.inl B))).mp hm
    change X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) at hh
    exact hh
  have hN : X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) := by
    have hm : (Sum.inr (Sum.inl N) : GramIntrinsicDamagedVertex p)∈
        (gramIntrinsicDamagedGraph p).neighborFinset (.inl X) := by
      rw [hneighbors]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hh := (SimpleGraph.mem_neighborFinset (G := gramIntrinsicDamagedGraph p)
      (.inl X) (.inr (.inl N))).mp hm
    change X∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p N) at hh
    exact hh
  exact ⟨gramCorePathBoundaryFiber_card p B X hB,gramCorePathBoundaryFiber_card p N X hN⟩

/-- This is a literal endpoint-fiber equivalence, not a cardinal or
sample-kernel premise. -/
noncomputable def gramTwoCleanNeighborsEndpointEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    gramCorePathBoundaryFiber p N X ≃ gramCorePathBoundaryFiber p B X where
  toFun a := ⟨gramOppositeEndpoint a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    gramTwoCleanNeighbors_opposite_mem p W hmin B N hne X hneighbors a.val
      (Finset.mem_filter.mp a.property).2.1 (Finset.mem_filter.mp a.property).2.2,
    (gramOppositeEndpoint_sample_class p a.val).trans (Finset.mem_filter.mp a.property).2.2⟩⟩
  invFun a := ⟨gramOppositeEndpoint a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    gramTwoCleanNeighbors_opposite_mem p W hmin N B (Ne.symm hne) X
      (hneighbors.trans (Finset.pair_comm _ _)) a.val
      (Finset.mem_filter.mp a.property).2.1 (Finset.mem_filter.mp a.property).2.2,
    (gramOppositeEndpoint_sample_class p a.val).trans (Finset.mem_filter.mp a.property).2.2⟩⟩
  left_inv a := Subtype.ext (gramOppositeEndpoint_involutive a.val)
  right_inv a := Subtype.ext (gramOppositeEndpoint_involutive a.val)

/-- An actual sorted N boundary covers precisely the opposite B endpoints. -/
theorem gramTwoCleanNeighbors_opposite_cover {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (A : GramCorePathBoundary p N X) (a : GramSampleEndpoint k)
    (he : a.1∈gramIntrinsicCleanBlockEdges p B) (ha : gramSampleEndpointClass p a=X) :
    ∃j,gramOppositeEndpoint (A.endpoint j)=a := by
  have he' := gramTwoCleanNeighbors_opposite_mem p W hmin N B (Ne.symm hne) X
    (hneighbors.trans (Finset.pair_comm _ _)) a he ha
  have ha' : gramSampleEndpointClass p (gramOppositeEndpoint a)=X :=
    (gramOppositeEndpoint_sample_class p a).trans ha
  obtain ⟨j,hj⟩ := A.cover (gramOppositeEndpoint a) he' ha'
  exact ⟨j,(congrArg gramOppositeEndpoint hj).trans (gramOppositeEndpoint_involutive a)⟩

/-- The selected retained endpoints cross under the ORIGINAL raw pairing.
This is derived from clean B and the actual corner fiber bijection. -/
theorem gramTwoCleanNeighbors_opposite_mate_endpoint {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (A : GramCorePathBoundary p N X) (j u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u))=
      gramOppositeEndpoint (A.endpoint (if j=0 then 1 else 0)) := by
  have he := gramTwoCleanNeighbors_opposite_mem p W hmin B N hne X hneighbors (A.endpoint j)
    (A.member j).1 (A.member j).2
  have hs : gramSampleEndpointClass p (gramOppositeEndpoint (A.endpoint j))=X :=
    (gramOppositeEndpoint_sample_class p (A.endpoint j)).trans (A.member j).2
  have hmate := gramIntrinsicCleanBlockEdges_mate_mem p W B
    (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u)
    (by simpa only [gramEndpointSlot_edge] using he)
  have hsample : gramSampleEndpointClass p
      (gramSlotEndpoint (W.val.val (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u)))=X := by
    rw [gramSlotEndpoint_sample_class]
    have hh := congrArg Prod.fst (W.property (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u))
    change Quotient.mk p.sample
        (gramFactorSample (W.val.val (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u)).1)=
      Quotient.mk p.sample (gramFactorSample (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u).1) at hh
    rw [gramEndpointSlot_sample_class] at hh
    exact hh.trans hs
  obtain ⟨t,ht⟩ := gramTwoCleanNeighbors_opposite_cover p W hmin B N hne X hneighbors A
    (gramSlotEndpoint (W.val.val (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u))) hmate hsample
  fin_cases j <;> fin_cases t
  · exact False.elim (gram_same_endpoint_mate_impossible p W (gramOppositeEndpoint (A.endpoint 0)) u ht.symm)
  · exact ht.symm
  · exact ht.symm
  · exact False.elim (gram_same_endpoint_mate_impossible p W (gramOppositeEndpoint (A.endpoint 1)) u ht.symm)

/-- Actual generated specialization: the original minimum and its real
pairing supply the only minimality fact used above. -/
noncomputable def gramGeneratedTwoCleanNeighborsEndpointEquiv {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)}) :
    gramCorePathBoundaryFiber (gramMinimalPattern W) N X≃
      gramCorePathBoundaryFiber (gramMinimalPattern W) B X :=
  gramTwoCleanNeighborsEndpointEquiv (gramMinimalPattern W) (gramMinimalPairing W) rfl B N hne X hneighbors

/-- In the generated specialization this is literally the original W
mate, with no supplied minimum or retained-pair crossing premise. -/
theorem gramGeneratedTwoCleanNeighbors_opposite_mate_endpoint {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (B N : GramIntrinsicCleanBlocks (gramMinimalPattern W)) (hne : B≠N)
    (X : Quotient (gramMinimalPattern W).sample)
    (hneighbors : (gramIntrinsicDamagedGraph (gramMinimalPattern W)).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (A : GramCorePathBoundary (gramMinimalPattern W) N X) (j u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot (gramOppositeEndpoint (A.endpoint j)) u))=
      gramOppositeEndpoint (A.endpoint (if j=0 then 1 else 0)) :=
  gramTwoCleanNeighbors_opposite_mate_endpoint (gramMinimalPattern W) (gramMinimalPairing W) rfl
    B N hne X hneighbors A j u

end EllipsoidFitting.Graph.CompressedLiftGram

end
