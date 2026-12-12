import graph.offdiag.gram.all.core
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.core.path
import graph.offdiag.gram.bare.core
import graph.offdiag.gram.core.path_sample_relations

/-!
# Two edge permutation independent

This module collects the following parts, each in its own section:

- `pivot_boundary_data`: Actual clean-pivot boundary data and its cyclic transport
- `two_edge_boundary`: Actual endpoint-state chart of a clean two-edge block
- `two_edge_mates`: Actual state-preserving mates in a clean two-edge block
- `two_edge_permutation`: One actual port permutation at both ends of a clean two-edge unit
- `two_edge_erasure_chart`: The actual nonwrapping erasure chart of a clean two-edge block
- `two_edge_permutation_independent`: The actual port permutation is independent of sample-state choice
-/

/-! ## `pivot_boundary_data` -/

section

/-! # Actual clean-pivot boundary data and its cyclic transport

Only the genuine labels, middle incidence and strengthened original root
branch are retained here. They are extracted from a real pivot and then
transported through the actual cyclic quotient and graph equivalences.
There is no freely chosen decoder, root address or component label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cleanBoundaryDataQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanBoundaryDataCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

structure GramCleanPivotBoundaryData {k : ℕ} (p : GramWickPattern k)
    (z : GramIntrinsicTaggedCorePort p) where
  retainedBlock : GramIntrinsicCleanBlocks p
  unitBlock : GramIntrinsicCleanBlocks p
  leftSample : Quotient p.sample
  freshSample : Quotient p.sample
  block_ne : retainedBlock≠unitBlock
  sample_ne : leftSample≠freshSample
  middle : freshSample∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p unitBlock)
  boundary :
    ((gramIntrinsicTaggedCorePort_attachment z).val=Sum.inl leftSample ∧
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p unitBlock ∧
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=leftSample) ∨
    ((gramIntrinsicTaggedCorePort_attachment z).val=Sum.inr (Sum.inl retainedBlock) ∧
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p retainedBlock ∧
      gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=freshSample)

/-- The data is constructed from the actual pivot and its true original
root incidence; no middle or neighbor condition is left to an oracle. -/
def GramCleanLongStripPivot.boundaryData {k : ℕ} {p : GramWickPattern k}
    {C : GramIntrinsicCoreSegmentClass p} (P : GramCleanLongStripPivot p C)
    (z : GramIntrinsicTaggedCorePort p)
    (hdata :
      (P.s=gramIntrinsicTaggedCorePort_attachment z ∧
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.N ∧
        gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.S) ∨
      (P.b=gramIntrinsicTaggedCorePort_attachment z ∧
        (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCleanBlockEdges p P.B ∧
        gramSampleEndpointClass p (gramIntrinsicTaggedCorePort_original z)=P.X)) :
    GramCleanPivotBoundaryData p z where
  retainedBlock:=P.B
  unitBlock:=P.N
  leftSample:=P.S
  freshSample:=P.X
  block_ne:=P.block_ne
  sample_ne:=P.sample_ne
  middle:=by
    have h:=P.middle_adj.symm
    change (gramIntrinsicDamagedGraph p).Adj P.x.val P.n.val at h
    rw [P.sample_fresh,P.block_unit] at h
    exact h
  boundary:=by
    rcases hdata with ⟨h,he,hs⟩|⟨h,he,hs⟩
    · exact Or.inl ⟨(congrArg Subtype.val h).symm.trans P.sample_left,he,hs⟩
    · exact Or.inr ⟨(congrArg Subtype.val h).symm.trans P.block_retained,he,hs⟩

/-- Actual cyclic transport of the required pivot data. The endpoint
membership and sample relation are carried by the literal original edge
permutation and the generated quotient equivalences. -/
noncomputable def GramCleanPivotBoundaryData.cyclicMap {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (e : Equiv.Perm (Fin k))
    (he : ∀i,e (nextIndex i)=nextIndex (e i))
    {z : GramIntrinsicTaggedCorePort (p.cyclicReindex e)}
    (D : GramCleanPivotBoundaryData (p.cyclicReindex e) z) :
    GramCleanPivotBoundaryData p (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z) where
  retainedBlock:=gramIntrinsicCleanBlockCyclicEquiv p e he D.retainedBlock
  unitBlock:=gramIntrinsicCleanBlockCyclicEquiv p e he D.unitBlock
  leftSample:=p.cyclicSampleEquiv e D.leftSample
  freshSample:=p.cyclicSampleEquiv e D.freshSample
  block_ne:=fun h=>D.block_ne ((gramIntrinsicCleanBlockCyclicEquiv p e he).injective h)
  sample_ne:=fun h=>D.sample_ne ((p.cyclicSampleEquiv e).injective h)
  middle:=by
    exact (gramIntrinsicDamagedBlockCyclicEquiv_sample_mem p e he
      (Sum.inl D.unitBlock) D.freshSample).mp D.middle
  boundary:=by
    have ht : (gramIntrinsicTaggedCorePort_attachment
        (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z)).val=
        gramIntrinsicDamagedVertexCyclicEquiv p e he (gramIntrinsicTaggedCorePort_attachment z).val := rfl
    have ho:=gramIntrinsicTaggedCorePortCyclicEquiv_original p W e he z
    have hclass : gramSampleEndpointClass p
        (gramIntrinsicTaggedCorePort_original (gramIntrinsicTaggedCorePortCyclicEquiv p W e he z))=
        p.cyclicSampleEquiv e (gramSampleEndpointClass (p.cyclicReindex e)
          (gramIntrinsicTaggedCorePort_original z)) := by
      rw [ho]
      exact (gramSampleEndpointClass_cyclic p e he _).symm
    rcases D.boundary with ⟨ha,hm,hs⟩|⟨ha,hm,hs⟩
    · refine Or.inl ⟨?_,?_,?_⟩
      · rw [ht,ha]
        rfl
      · rw [ho]
        exact (gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he D.unitBlock _).mp hm
      · exact hclass.trans (congrArg (p.cyclicSampleEquiv e) hs)
    · refine Or.inr ⟨?_,?_,?_⟩
      · rw [ht,ha]
        rfl
      · rw [ho]
        exact (gramIntrinsicCleanBlockCyclicEquiv_edge_mem p e he D.retainedBlock _).mp hm
      · exact hclass.trans (congrArg (p.cyclicSampleEquiv e) hs)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `two_edge_boundary` -/

section

/-! # Actual endpoint-state chart of a clean two-edge block

The real two-endpoint boundary projects bijectively onto the two original
edges. Thus its endpoint-side vector is derived from actual labels. State
zero has the chosen sample class; state one has the unique other active
class. No side-alignment or matching-closure premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cleanTwoEdgeQuotientFintype
    {X : Type*} [Finite X] (r : Setoid X) : Fintype (Quotient r) := Fintype.ofFinite _

theorem gramSampleEndpointClass_mem_active {n : ℕ} (p : GramWickPattern n)
    (F : Finset (Fin n)) (a : GramSampleEndpoint n) (ha : a.1∈F) :
    gramSampleEndpointClass p a∈gramActiveSamples p F := by
  rcases a with ⟨e,t⟩
  fin_cases t
  · exact (mem_gramActiveSamples p F _).mpr (gramSampleDegree_source_pos p F e ha)
  · exact (mem_gramActiveSamples p F _).mpr (gramSampleDegree_target_pos p F e ha)

theorem gramCleanTwoEdge_nonloop {n : ℕ} (p : GramWickPattern n)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hcard : (gramIntrinsicCleanBlockEdges p B).card=2) (e : Fin n)
    (he : e∈gramIntrinsicCleanBlockEdges p B) :
    Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e) := by
  intro hloop
  have ha := (gramIntrinsicCleanBlock_active_card p W B).trans hcard
  have hs := gramIntrinsicCleanBlock_loop_active_singleton p B e he hloop
  have hc := congrArg Finset.card hs
  simp only [Finset.card_singleton] at hc
  omega

private theorem cleanTwoEdge_endpoint_class_injective {n : ℕ} (p : GramWickPattern n)
    (e : Fin n) (hne : Quotient.mk p.sample e≠Quotient.mk p.sample (nextIndex e)) :
    Function.Injective (fun t : Fin 2 => gramSampleEndpointClass p (e,t)) := by
  intro t u h
  fin_cases t <;> fin_cases u
  · rfl
  · exact False.elim (hne (by simpa [gramSampleEndpointClass] using h))
  · exact False.elim (hne (by simpa [gramSampleEndpointClass] using h.symm))
  · rfl

theorem gramCleanTwoEdgeBoundary_edge_injective {n : ℕ} (p : GramWickPattern n)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hcard : (gramIntrinsicCleanBlockEdges p B).card=2) (S : Quotient p.sample)
    (A : GramCorePathBoundary p B S) :
    Function.Injective (fun j : Fin 2 => (A.endpoint j).1) := by
  intro i j hij
  change (A.endpoint i).1=(A.endpoint j).1 at hij
  apply A.endpoint.injective
  apply Prod.ext hij
  have hn := gramCleanTwoEdge_nonloop p W B hcard (A.endpoint i).1 (A.member i).1
  apply cleanTwoEdge_endpoint_class_injective p (A.endpoint i).1 hn
  have hh := (A.member i).2.trans (A.member j).2.symm
  change gramSampleEndpointClass p ((A.endpoint i).1,(A.endpoint i).2)=
    gramSampleEndpointClass p ((A.endpoint j).1,(A.endpoint j).2) at hh
  rw [←hij] at hh
  exact hh

theorem gramCleanTwoEdgeBoundary_edge_cover {n : ℕ} (p : GramWickPattern n)
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hcard : (gramIntrinsicCleanBlockEdges p B).card=2) (S : Quotient p.sample)
    (A : GramCorePathBoundary p B S) (e : Fin n)
    (he : e∈gramIntrinsicCleanBlockEdges p B) : ∃ j : Fin 2,(A.endpoint j).1=e := by
  classical
  let F := Finset.univ.image (fun j : Fin 2 => (A.endpoint j).1)
  have hsub : F⊆gramIntrinsicCleanBlockEdges p B := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact (A.member j).1
  have hc : F.card=2 := by
    rw [Finset.card_image_of_injective _ (gramCleanTwoEdgeBoundary_edge_injective p W B hcard S A)]
    simp
  have hEq : F=gramIntrinsicCleanBlockEdges p B :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm : e∈F := by rw [hEq];exact he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
  exact ⟨j,hj⟩

private theorem chart_fresh_edge_mem {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (j : Fin 2) : FiniteDoubleGap.edgeEquiv L (.inr j)∈gramIntrinsicCleanBlockEdges p B := by
  rw [hB]
  fin_cases j
  · change FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))∈_
    rw [FiniteDoubleGap.edgeEquiv_left];exact Finset.mem_insert_self _ _
  · change FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2))∈_
    rw [FiniteDoubleGap.edgeEquiv_right];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private theorem chart_clean_card {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L}) :
    (gramIntrinsicCleanBlockEdges p B).card=2 := by
  rw [hB,Finset.card_pair (FiniteDoubleGap.left_ne_right L)]

noncomputable def gramCorePathFreshBoundaryIndex {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S : Quotient p.sample) (A : GramCorePathBoundary p B S) (j : Fin 2) : Fin 2 :=
  Classical.choose (gramCleanTwoEdgeBoundary_edge_cover p W B (chart_clean_card L p B hB) S A
    (FiniteDoubleGap.edgeEquiv L (.inr j)) (chart_fresh_edge_mem L p B hB j))

noncomputable def gramCorePathFreshBoundarySide {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S : Quotient p.sample) (A : GramCorePathBoundary p B S) (j : Fin 2) : Fin 2 :=
  (A.endpoint (gramCorePathFreshBoundaryIndex L p W B hB S A j)).2

theorem gramCorePathFreshBoundarySide_sample {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S : Quotient p.sample) (A : GramCorePathBoundary p B S) (j : Fin 2) :
    gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr j),
      gramCorePathFreshBoundarySide L p W B hB S A j)=S := by
  let t := gramCorePathFreshBoundaryIndex L p W B hB S A j
  have ht : (A.endpoint t).1=FiniteDoubleGap.edgeEquiv L (.inr j) :=
    Classical.choose_spec (gramCleanTwoEdgeBoundary_edge_cover p W B (chart_clean_card L p B hB) S A
      (FiniteDoubleGap.edgeEquiv L (.inr j)) (chart_fresh_edge_mem L p B hB j))
  have he : (FiniteDoubleGap.edgeEquiv L (.inr j),
      gramCorePathFreshBoundarySide L p W B hB S A j)=A.endpoint t := Prod.ext ht.symm rfl
  rw [he]
  exact (A.member t).2

/-- The two state classes are actual consequences of the clean boundary.
The side array is derived, so no sample-alignment oracle occurs. -/
theorem gramCorePathFreshBoundary_states {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S : Quotient p.sample) (A : GramCorePathBoundary p B S) :
    ∃ T : Quotient p.sample,S≠T ∧ ∀ j t : Fin 2,
      gramSampleEndpointClass p (FiniteDoubleGap.edgeEquiv L (.inr j),
        gramCorePathSidePerm (gramCorePathFreshBoundarySide L p W B hB S A j) t)=
          if t=0 then S else T := by
  classical
  let side := gramCorePathFreshBoundarySide L p W B hB S A
  let F := gramActiveSamples p (gramIntrinsicCleanBlockEdges p B)
  let f (j t : Fin 2) := gramSampleEndpointClass p
    (FiniteDoubleGap.edgeEquiv L (.inr j),gramCorePathSidePerm (side j) t)
  have h0 (j : Fin 2) : f j 0=S := by
    dsimp only [f]
    rw [gramCorePathSidePerm_zero]
    exact gramCorePathFreshBoundarySide_sample L p W B hB S A j
  have hm (j t : Fin 2) : f j t∈F :=
    gramSampleEndpointClass_mem_active p _ _ (chart_fresh_edge_mem L p B hB j)
  have hn (j : Fin 2) : f j 1≠S := by
    intro h
    have hne := gramCleanTwoEdge_nonloop p W B (chart_clean_card L p B hB)
      (FiniteDoubleGap.edgeEquiv L (.inr j)) (chart_fresh_edge_mem L p B hB j)
    have he := cleanTwoEdge_endpoint_class_injective p _ hne (h.trans (h0 j).symm)
    have hh : (1 : Fin 2)=0 := (gramCorePathSidePerm (side j)).injective he
    norm_num at hh
  have hS : S∈F := by rw [←h0 0];exact hm 0 0
  have hc : (F.erase S).card=1 := by
    rw [Finset.card_erase_of_mem hS]
    have hF := (gramIntrinsicCleanBlock_active_card p W B).trans (chart_clean_card L p B hB)
    change F.card=2 at hF
    omega
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hc
  have h1 (j : Fin 2) : f j 1=T := by
    apply Finset.mem_singleton.mp
    rw [←hT]
    exact Finset.mem_erase.mpr ⟨hn j,hm j 1⟩
  refine ⟨T,?_,?_⟩
  · intro he
    exact hn 0 ((h1 0).trans he.symm)
  · intro j t
    change f j t=if t=0 then S else T
    fin_cases t
    · simpa using h0 j
    · simpa using h1 j

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `two_edge_mates` -/

section

/-! # Actual state-preserving mates in a clean two-edge block

The side chart comes from the actual clean incidence boundary. Clean
support closure and its two distinct actual sample states force every
new-slot mate onto the other edge at the same state. No state alignment,
closure, sample-kernel or minimum premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

private theorem corePath_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh => h (Fin.ext hh)
    have hj := j.isLt
    omega

private theorem corePath_fin_two_other (j l : Fin 2) (h : l≠j) :
    l=if j=0 then 1 else 0 := by
  rcases corePath_fin_two_cases j with rfl|rfl <;>
    rcases corePath_fin_two_cases l with rfl|rfl <;> simp_all

private theorem corePath_state_injective {X : Type*} (S T : X) (hne : S≠T) :
    Function.Injective (fun t : Fin 2 => if t=0 then S else T) := by
  intro i j h
  rcases corePath_fin_two_cases i with rfl|rfl <;>
    rcases corePath_fin_two_cases j with rfl|rfl <;> simp_all

/-- The fresh slot chart covers precisely the actual two deleted edges. -/
private theorem corePath_fresh_slot_cover {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (s : Fin 2→ Fin 2) (x : GramWickSlot (k+2))
    (hx : x.1.1∈gramIntrinsicCleanBlockEdges p B) :
    ∃z : GramCorePathNewCoordinates,x=gramCorePathNewStateSlot L s z := by
  obtain ⟨z,hz⟩ := (gramCorePathSlotEquiv L).surjective x
  cases z with
  | inl y =>
    change gramCorePathOldSlot L y=x at hz
    have hh := hx
    rw [←hz,gramCorePathOldSlot_factor,hB] at hh
    rcases Finset.mem_insert.mp hh with h|h
    · exact False.elim (FiniteDoubleGap.old_ne_left L y.1.1 h)
    · exact False.elim (FiniteDoubleGap.old_ne_right L y.1.1 (Finset.mem_singleton.mp h))
  | inr y =>
    change gramCorePathNewSlot L y=x at hz
    obtain ⟨z,rfl⟩ := (gramCorePathNewSlotEquiv s).surjective y
    exact ⟨z,hz.symm⟩

/-- The actual raw mate crosses the two fresh edges and preserves the
old/fresh state derived from the genuine boundary. -/
theorem gramCorePathFreshMate_exists {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S : Quotient p.sample) (A : GramCorePathBoundary p B S) (j t u : Fin 2) :
    ∃v : Fin 2,
      W.val.val (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))=
        gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A)
          ((if j=0 then 1 else 0,t),v) := by
  let s := gramCorePathFreshBoundarySide L p W B hB S A
  let x := gramCorePathNewStateSlot L s ((j,t),u)
  have hx : x.1.1∈gramIntrinsicCleanBlockEdges p B := by
    dsimp only [x]
    simp only [gramCorePathNewStateSlot_apply,gramCorePathNewSlot_factor,
      gramCorePathNewSlotEquiv_apply,gramEndpointSlot_edge]
    rw [hB]
    rcases corePath_fin_two_cases j with rfl|rfl
    · rw [FiniteDoubleGap.edgeEquiv_left]
      exact Finset.mem_insert_self _ _
    · rw [FiniteDoubleGap.edgeEquiv_right]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmx := gramIntrinsicCleanBlockEdges_mate_mem p W B x hx
  obtain ⟨⟨⟨j',t'⟩,v⟩,hy⟩ := corePath_fresh_slot_cover L p B hB s (W.val.val x) hmx
  obtain ⟨T,hST,hstates⟩ := gramCorePathFreshBoundary_states L p W B hB S A
  have hclass (a b c : Fin 2) :
      Quotient.mk p.sample (gramFactorSample (gramCorePathNewStateSlot L s ((a,b),c)).1)=
        if b=0 then S else T := by
    rw [gramCorePathNewStateSlot_sample,←gramSampleEndpointClass_index]
    exact hstates a b
  have hs := congrArg Prod.fst (W.property x)
  change Quotient.mk p.sample (gramFactorSample (W.val.val x).1)=
    Quotient.mk p.sample (gramFactorSample x.1) at hs
  rw [hy] at hs
  change Quotient.mk p.sample (gramFactorSample (gramCorePathNewStateSlot L s ((j',t'),v)).1)=
    Quotient.mk p.sample (gramFactorSample (gramCorePathNewStateSlot L s ((j,t),u)).1) at hs
  rw [hclass,hclass] at hs
  have ht : t'=t := corePath_state_injective S T hST hs
  subst t'
  have hj : j'≠j := by
    intro hj
    subst j'
    apply gram_same_endpoint_mate_impossible p W (gramSlotEndpoint x) (gramSlotPort x)
    rw [gramEndpointSlot_eta,hy]
    dsimp only [x]
    simp only [gramCorePathNewStateSlot_apply,gramCorePathNewSlotEquiv_apply,
      gramCorePathNewSlot_endpoint]
  have ho := corePath_fin_two_other j j' hj
  refine ⟨v,?_⟩
  simpa only [s,x,ho] using hy

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `two_edge_permutation` -/

section

/-! # One actual port permutation at both ends of a clean two-edge unit

The permutation is read from the original mate at state zero. Coordinate
class preservation and within-edge port injectivity force the same
permutation at state one. Together with the actual old restriction this
recovers the original raw pairing. No old sample-kernel or clean-boundary
claim is made about the restricted word.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
  (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (S : Quotient p.sample) (A : GramCorePathBoundary p B S)

private theorem freshMate_coordinate (j t u v : Fin 2)
    (h : W.val.val (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))=
      gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A)
        ((if j=0 then 1 else 0,t),v)) :
    Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (if j=0 then 1 else 0)),v)=
      Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr j),u) := by
  have hc := congrArg Prod.snd (W.property
    (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u)))
  change Quotient.mk p.coordinate (gramFactorCoordinate
    (W.val.val (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))).1)=
      Quotient.mk p.coordinate (gramFactorCoordinate
        (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u)).1) at hc
  rw [h,gramCorePathNewStateSlot_coordinate,gramCorePathNewStateSlot_coordinate] at hc
  exact hc

noncomputable def gramCorePathFreshPort (u : Fin 2) : Fin 2 :=
  Classical.choose (gramCorePathFreshMate_exists L p W B hB S A 0 0 u)

theorem gramCorePathFreshPort_mates (u : Fin 2) :
    W.val.val (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((0,0),u))=
      gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A)
        ((1,0),gramCorePathFreshPort L p W B hB S A u) := by
  simpa [gramCorePathFreshPort] using
    Classical.choose_spec (gramCorePathFreshMate_exists L p W B hB S A 0 0 u)

theorem gramCorePathFreshPort_coordinate (u : Fin 2) :
    Quotient.mk p.coordinate
      (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),gramCorePathFreshPort L p W B hB S A u)=
        Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),u) := by
  simpa using freshMate_coordinate L p W B hB S A 0 0 u
    (gramCorePathFreshPort L p W B hB S A u) (gramCorePathFreshPort_mates L p W B hB S A u)

theorem gramCorePathFreshPort_injective : Function.Injective (gramCorePathFreshPort L p W B hB S A) := by
  intro u v h
  apply gramCoordinateClass_port_injective p (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)))
  exact (gramCorePathFreshPort_coordinate L p W B hB S A u).symm.trans
    ((congrArg (fun z : Fin 2 => Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),z)) h).trans
      (gramCorePathFreshPort_coordinate L p W B hB S A v))

noncomputable def gramCorePathFreshPermutation : Equiv.Perm (Fin 2) :=
  Equiv.ofBijective (gramCorePathFreshPort L p W B hB S A)
    ⟨gramCorePathFreshPort_injective L p W B hB S A,
      Finite.surjective_of_injective (gramCorePathFreshPort_injective L p W B hB S A)⟩

@[simp] theorem gramCorePathFreshPermutation_apply (u : Fin 2) :
    gramCorePathFreshPermutation L p W B hB S A u=gramCorePathFreshPort L p W B hB S A u := rfl

theorem gramCorePathFreshPermutation_coordinate (u : Fin 2) :
    Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),
      gramCorePathFreshPermutation L p W B hB S A u)=
        Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),u) :=
  gramCorePathFreshPort_coordinate L p W B hB S A u

/-- Both genuine sample states use the same actual two-port permutation. -/
theorem gramCorePathFreshPermutation_mates (j t u : Fin 2) :
    W.val.val (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))=
      gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A)
        (gramCorePathNewMate (gramCorePathFreshPermutation L p W B hB S A) ((j,t),u)) := by
  obtain ⟨v,hv⟩ := gramCorePathFreshMate_exists L p W B hB S A j t u
  have hc := freshMate_coordinate L p W B hB S A j t u v hv
  by_cases hj : j=0
  · subst j
    have hc' : Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),v)=
        Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),u) := by simpa using hc
    have hport : v=gramCorePathFreshPermutation L p W B hB S A u :=
      gramCoordinateClass_port_injective p (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)))
        (hc'.trans (gramCorePathFreshPermutation_coordinate L p W B hB S A u).symm)
    simpa [gramCorePathNewMate,hport] using hv
  · have hj' : j=1 := by
      apply Fin.ext
      have hn : j.val≠0 := fun h => hj (Fin.ext h)
      have hl := j.isLt
      omega
    subst j
    have hc' : Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2)),v)=
        Quotient.mk p.coordinate (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)),u) := by simpa using hc
    have hp := gramCorePathFreshPermutation_coordinate L p W B hB S A
      ((gramCorePathFreshPermutation L p W B hB S A).symm u)
    rw [Equiv.apply_symm_apply] at hp
    have hport : v=(gramCorePathFreshPermutation L p W B hB S A).symm u :=
      gramCoordinateClass_port_injective p (FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))) (hc'.trans hp)
    simpa [gramCorePathNewMate,hport] using hv

/-- Fixed-chart erasure and the permutation read from the original mates
rebuild the original raw pairing exactly. This does not identify the old
sample kernel or assert an old clean incidence after erasure. -/
theorem gramCorePathFreshRaw_rebuild :
    W.val=gramCorePathInsert L (gramCorePathFreshBoundarySide L p W B hB S A)
      (gramCorePathFreshPermutation L p W B hB S A) (gramCorePathRestrictedOldRaw L p W B hB) := by
  apply Wick.Pairing.ext
  intro x
  obtain ⟨x,rfl⟩ := (gramCorePathSlotEquiv L).surjective x
  cases x with
  | inl x =>
    change W.val.val (gramCorePathOldSlot L x)=
      (gramCorePathInsert L (gramCorePathFreshBoundarySide L p W B hB S A)
        (gramCorePathFreshPermutation L p W B hB S A)
        (gramCorePathRestrictedOldRaw L p W B hB)).val (gramCorePathOldSlot L x)
    exact (gramCorePathRestrictedOldRaw_mates L p W B hB x).trans
      (gramCorePathInsert_old L (gramCorePathFreshBoundarySide L p W B hB S A)
        (gramCorePathFreshPermutation L p W B hB S A) (gramCorePathRestrictedOldRaw L p W B hB) x).symm
  | inr x =>
    obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ :=
      (gramCorePathNewSlotEquiv (gramCorePathFreshBoundarySide L p W B hB S A)).surjective x
    change W.val.val
      (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))=
        (gramCorePathInsert L (gramCorePathFreshBoundarySide L p W B hB S A)
          (gramCorePathFreshPermutation L p W B hB S A)
          (gramCorePathRestrictedOldRaw L p W B hB)).val
            (gramCorePathNewStateSlot L (gramCorePathFreshBoundarySide L p W B hB S A) ((j,t),u))
    rw [gramCorePathInsert_new_state]
    exact gramCorePathFreshPermutation_mates L p W B hB S A j t u

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `two_edge_erasure_chart` -/

section

/-! # The actual nonwrapping erasure chart of a clean two-edge block

A real two-edge support avoiding the literal last edge determines sorted
old gaps. The boundary and its side states are derived from the actual
clean incidence. Restriction plus the port permutation rebuilds the
original raw pairing. Last-slot units require cyclic reindexing first;
no old generated-kernel or old clean-boundary assertion is made here.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.FiniteDoubleGap

private def layoutOfErasedPair {k : ℕ} (a b : Fin (k+2)) (hab : a< b)
    (hb : b≠Fin.last (k+1)) : Layout k where
  leftGap := ⟨a.val,by
    have ha := a.isLt
    have hb' := b.isLt
    have hab' : a.val< b.val := hab
    have hn : b.val≠k+1 := fun h => hb (Fin.ext h)
    omega⟩
  rightGap := ⟨b.val-1,by
    have ha := a.isLt
    have hb' := b.isLt
    have hab' : a.val< b.val := hab
    have hn : b.val≠k+1 := fun h => hb (Fin.ext h)
    omega⟩
  ordered := by
    change a.val≤ b.val-1
    have hab' : a.val< b.val := hab
    omega

private theorem layoutOfErasedPair_left {k : ℕ} (a b : Fin (k+2)) (hab : a< b)
    (hb : b≠Fin.last (k+1)) : left (layoutOfErasedPair a b hab hb)=a := by
  apply Fin.ext
  rfl

private theorem layoutOfErasedPair_right {k : ℕ} (a b : Fin (k+2)) (hab : a< b)
    (hb : b≠Fin.last (k+1)) : right (layoutOfErasedPair a b hab hb)=b := by
  apply Fin.ext
  change (b.val-1)+1=b.val
  have hab' : a.val< b.val := hab
  omega

/-- A two-edge subset avoiding the final literal edge has a real sorted
double-gap chart. The last-edge condition is not suppressed. -/
theorem exists_layout_of_two_edges {k : ℕ} (F : Finset (Fin (k+2)))
    (hcard : F.card=2) (hlast : Fin.last (k+1)∉F) :
    ∃L : Layout k,F={left L,right L} := by
  obtain ⟨a,b,hab,hF⟩ := Finset.card_eq_two.mp hcard
  have ha : a≠Fin.last (k+1) := by
    intro h
    apply hlast
    rw [hF,←h]
    exact Finset.mem_insert_self _ _
  have hb : b≠Fin.last (k+1) := by
    intro h
    apply hlast
    rw [hF,←h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  by_cases hlt : a< b
  · refine ⟨layoutOfErasedPair a b hlt hb,?_⟩
    rw [layoutOfErasedPair_left,layoutOfErasedPair_right]
    exact hF
  · have hgt : b< a := by
      have hn : a.val≠b.val := fun h => hab (Fin.ext h)
      change b.val< a.val
      change ¬a.val< b.val at hlt
      omega
    refine ⟨layoutOfErasedPair b a hgt ha,?_⟩
    rw [layoutOfErasedPair_left,layoutOfErasedPair_right]
    simpa only [Finset.pair_comm] using hF

end EllipsoidFitting.Graph.FiniteDoubleGap

namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Exact raw erasure/reconstruction from an actual nonwrapping clean
block. Both the side vector and permutation come from original data. -/
theorem gramCleanTwoEdge_erasure_chart {k : ℕ} (p : GramWickPattern (k+2))
    (W : GramPatternPairing p) (B : GramIntrinsicCleanBlocks p)
    (hcard : (gramIntrinsicCleanBlockEdges p B).card=2)
    (hlast : Fin.last (k+1)∉gramIntrinsicCleanBlockEdges p B) :
    ∃L : FiniteDoubleGap.Layout k,
      ∃hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L},
        ∃S : Quotient p.sample,∃A : GramCorePathBoundary p B S,
          W.val=gramCorePathInsert L (gramCorePathFreshBoundarySide L p W B hB S A)
            (gramCorePathFreshPermutation L p W B hB S A) (gramCorePathRestrictedOldRaw L p W B hB) := by
  obtain ⟨L,hB⟩ := FiniteDoubleGap.exists_layout_of_two_edges (gramIntrinsicCleanBlockEdges p B) hcard hlast
  obtain ⟨e,he⟩ := gramIntrinsicCleanBlockEdges_nonempty p B
  let S := gramSampleEndpointClass p (e,0)
  have hS : S∈gramActiveSamples p (gramIntrinsicCleanBlockEdges p B) :=
    gramSampleEndpointClass_mem_active p _ (e,0) he
  let A := gramCorePathBoundaryOfIncidence p B S hS
  exact ⟨L,hB,S,A,gramCorePathFreshRaw_rebuild L p W B hB S A⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `two_edge_permutation_independent` -/

section

/-! # The actual port permutation is independent of sample-state choice

At a fixed ordered pair of physical edges, coordinate preservation
characterizes the permutation. Choosing either actual sample boundary
therefore creates no additional permutation or state-choice entropy.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

theorem gramCorePathFreshPermutation_boundary_independent {k : ℕ}
    (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2)) (W : GramPatternPairing p)
    (B : GramIntrinsicCleanBlocks p)
    (hB : gramIntrinsicCleanBlockEdges p B={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (S T : Quotient p.sample) (A : GramCorePathBoundary p B S) (D : GramCorePathBoundary p B T) :
    gramCorePathFreshPermutation L p W B hB S A=gramCorePathFreshPermutation L p W B hB T D := by
  apply Equiv.ext
  intro u
  apply gramCoordinateClass_port_injective p (FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2)))
  exact (gramCorePathFreshPermutation_coordinate L p W B hB S A u).trans
    (gramCorePathFreshPermutation_coordinate L p W B hB T D u).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
