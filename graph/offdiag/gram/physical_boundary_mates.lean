import graph.offdiag.gram.core.path_old_coordinate_degrees
import graph.offdiag.gram.core.path_sample_relations
import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.independent.cycle_detector
import graph.offdiag.gram.two.clean_neighbor
import graph.offdiag.gram.clean.two_edge_permutation_independent

/-!
# Physical boundary mates

This module collects the following parts, each in its own section:

- `old_endpoint_preimage`: Literal retained-endpoint coordinates of a double-gap erasure
- `gap_array_decoder`: Descending original-position reconstruction of gap arrays
- `endpoint_pair_chart`: Literal endpoint alignment for a sorted two-edge erasure chart
- `physical_boundary_mates`: Actual opposite mates in physical left/right edge order
-/

/-! ## `old_endpoint_preimage` -/

section

/-! # Literal retained-endpoint coordinates of a double-gap erasure

The old endpoint embedding is injective and preserves the actual Gaussian
slot. Every endpoint outside the two erased edges has a unique old
preimage. No statement about old generated classes or clean support is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

@[simp] theorem gramCorePathOldEndpoint_slot {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint k) (u : Fin 2) :
    gramCorePathOldSlot L (gramEndpointSlot a u)=gramEndpointSlot (gramCorePathOldEndpoint L a) u := by
  rcases a with ⟨e,s⟩
  fin_cases s <;> fin_cases u <;> rfl

@[simp] theorem gramCorePathOldSlot_endpoint_any {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (x : GramWickSlot k) :
    gramSlotEndpoint (gramCorePathOldSlot L x)=gramCorePathOldEndpoint L (gramSlotEndpoint x) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := (gramEndpointSlotEquiv k).surjective x
  change gramSlotEndpoint (gramCorePathOldSlot L (gramEndpointSlot a u))=
    gramCorePathOldEndpoint L (gramSlotEndpoint (gramEndpointSlot a u))
  rw [gramEndpointSlot_endpoint]
  change gramSlotEndpoint (gramCorePathOldSlot L (gramEndpointSlot a u))=(FiniteDoubleGap.old L a.1,a.2)
  exact gramCorePathOldSlot_endpoint L a u

theorem gramCorePathOldEndpoint_preimage_exists {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint (k+2)) (hl : a.1≠FiniteDoubleGap.left L)
    (hr : a.1≠FiniteDoubleGap.right L) :
    ∃b : GramSampleEndpoint k,gramCorePathOldEndpoint L b=a := by
  obtain ⟨e,he⟩ := (FiniteDoubleGap.edgeEquiv L).surjective a.1
  cases e with
  | inl e =>
    refine ⟨(e,a.2),Prod.ext ?_ rfl⟩
    change FiniteDoubleGap.old L e=a.1
    simpa only [FiniteDoubleGap.edgeEquiv_old] using he
  | inr j =>
    fin_cases j
    · change FiniteDoubleGap.edgeEquiv L (.inr (0 : Fin 2))=a.1 at he
      have hh : FiniteDoubleGap.left L=a.1 := by
        simpa only [FiniteDoubleGap.edgeEquiv_left] using he
      exact False.elim (hl hh.symm)
    · change FiniteDoubleGap.edgeEquiv L (.inr (1 : Fin 2))=a.1 at he
      have hh : FiniteDoubleGap.right L=a.1 := by
        simpa only [FiniteDoubleGap.edgeEquiv_right] using he
      exact False.elim (hr hh.symm)

noncomputable def gramCorePathOldEndpointPreimage {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint (k+2)) (hl : a.1≠FiniteDoubleGap.left L)
    (hr : a.1≠FiniteDoubleGap.right L) : GramSampleEndpoint k :=
  Classical.choose (gramCorePathOldEndpoint_preimage_exists L a hl hr)

theorem gramCorePathOldEndpointPreimage_spec {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (a : GramSampleEndpoint (k+2)) (hl : a.1≠FiniteDoubleGap.left L)
    (hr : a.1≠FiniteDoubleGap.right L) :
    gramCorePathOldEndpoint L (gramCorePathOldEndpointPreimage L a hl hr)=a :=
  Classical.choose_spec (gramCorePathOldEndpoint_preimage_exists L a hl hr)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_array_decoder` -/

section

/-! # Descending original-position reconstruction of gap arrays

Head data of an r+1 array decorate original edge r, then the remaining
r lower gaps are reconstructed. All insertions after higher edges keep
the lower original prefix fixed. The definition uses precisely these
literal positions and the supplied finite independent records.
The generated deficit and exact full finite-label weight telescope.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramOrderedGapArrayInsert : (r n : ℕ) →
    {q : ℕ} → (hq : 0< q) → r≤ q → GramIndependentGapArray r n →
      GramMinimalConfiguration q → GramMinimalConfiguration (q+n)
  | 0,0,_,_,_,_,Q => Q
  | 0,n+1,_,_,_,C,_ => nomatch C
  | r+1,n,q,hq,hr,C,Q =>
    let R := gramOrderedGapInsert hq ⟨r,by omega⟩ C.1.val C.2.1 Q
    gramMinimalConfigurationLengthEquiv (by have hc:=C.1.isLt;omega :
      (q+C.1.val)+(n-C.1.val)=q+n)
      (gramOrderedGapArrayInsert r (n-C.1.val) (by omega) (by omega) C.2.2 R)

 theorem gramOrderedGapArrayInsert_weight (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedGapArrayInsert r n hq hr C Q) d m =
      gramIndependentGapArrayWeight d m r n C * gramMinimalColorWeight Q d m := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => simp only [gramOrderedGapArrayInsert,gramIndependentGapArrayWeight,one_mul]
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArrayInsert,gramMinimalConfigurationLengthEquiv_weight,ih,
      gramOrderedGapInsert_weight]
    change _ = (gramIndependentGapDecorationWeight C.1.val d m C.2.1 *
      gramIndependentGapArrayWeight d m r (n-C.1.val) C.2.2)*gramMinimalColorWeight Q d m
    ring

 theorem gramOrderedGapArrayInsert_deficit (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramOrderedGapArrayInsert r n hq hr C Q).1=gramDimensionDeficit Q.1 := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArrayInsert,gramMinimalConfigurationLengthEquiv_deficit,ih,
      gramOrderedGapInsert_deficit]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `endpoint_pair_chart` -/

section

/-! # Literal endpoint alignment for a sorted two-edge erasure chart

The old occurrence at a sample gap is incoming or outgoing according to
its actual side. The equal-gap incoming-before-outgoing rule is explicit.
These literal endpoints map precisely to the opposite endpoints of the
two new edges in the fresh state. The last original edge remains old in
this Layout; a wrapping erasure first requires actual cyclic reindexing.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem endpointChart_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh => h (Fin.ext hh)
    have hj := j.isLt
    omega

noncomputable def gramEndpointAtIndex {k : ℕ} (i : Fin k) (s : Fin 2) : GramSampleEndpoint k :=
  if s=0 then (i,0) else (gramPrevIndex i,1)

@[simp] theorem gramEndpointAtIndex_index {k : ℕ} (i : Fin k) (s : Fin 2) :
    gramSampleEndpointIndex (gramEndpointAtIndex i s)=i := by
  rcases endpointChart_fin_two_cases s with rfl|rfl <;>
    simp [gramEndpointAtIndex,gramSampleEndpointIndex]

@[simp] theorem gramEndpointAtIndex_side {k : ℕ} (i : Fin k) (s : Fin 2) :
    (gramEndpointAtIndex i s).2=s := by
  rcases endpointChart_fin_two_cases s with rfl|rfl <;> simp [gramEndpointAtIndex]

def gramCorePathGap {k : ℕ} (L : FiniteDoubleGap.Layout k) (j : Fin 2) : Fin k :=
  if j=0 then L.leftGap else L.rightGap

noncomputable def gramCorePathChartEndpoint {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (j : Fin 2) : GramSampleEndpoint k :=
  gramEndpointAtIndex (gramCorePathGap L j) (s j)

@[simp] theorem gramCorePathChartEndpoint_index {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (j : Fin 2) :
    gramSampleEndpointIndex (gramCorePathChartEndpoint L s j)=gramCorePathGap L j :=
  gramEndpointAtIndex_index _ _

@[simp] theorem gramCorePathChartEndpoint_side {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (j : Fin 2) : (gramCorePathChartEndpoint L s j).2=s j :=
  gramEndpointAtIndex_side _ _

theorem gramCorePathChartEndpoint_ordered {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (hequal : L.leftGap=L.rightGap → s 0=1 ∧ s 1=0) :
    gramCorePathEndpointKey (gramCorePathChartEndpoint L s 0)<
      gramCorePathEndpointKey (gramCorePathChartEndpoint L s 1) := by
  unfold gramCorePathEndpointKey
  rw [gramCorePathChartEndpoint_index,gramCorePathChartEndpoint_side,
    gramCorePathChartEndpoint_index,gramCorePathChartEndpoint_side]
  change 2*L.leftGap.val+gramCorePathSideCode (s 0)<2*L.rightGap.val+gramCorePathSideCode (s 1)
  by_cases hg : L.leftGap=L.rightGap
  · rcases hequal hg with ⟨h0,h1⟩
    rw [hg,h0,h1]
    simp [gramCorePathSideCode]
  · have hne : L.leftGap.val≠L.rightGap.val := fun h => hg (Fin.ext h)
    have hle : L.leftGap.val≤ L.rightGap.val := L.ordered
    have h0 := gramCorePathSideCode_le_one (s 0)
    have h1 := gramCorePathSideCode_le_one (s 1)
    omega

noncomputable def gramCorePathChartEndpointEmbedding {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (hequal : L.leftGap=L.rightGap → s 0=1 ∧ s 1=0) :
    Fin 2↪GramSampleEndpoint k where
  toFun := gramCorePathChartEndpoint L s
  inj' := by
    have hne : gramCorePathChartEndpoint L s 0≠gramCorePathChartEndpoint L s 1 := by
      intro h
      have hh := congrArg gramCorePathEndpointKey h
      have ho := gramCorePathChartEndpoint_ordered L s hequal
      omega
    intro i j h
    rcases endpointChart_fin_two_cases i with rfl|rfl <;>
      rcases endpointChart_fin_two_cases j with rfl|rfl
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl

theorem gramCorePathOld_prev_left {k : ℕ} (L : FiniteDoubleGap.Layout k) :
    FiniteDoubleGap.old L (gramPrevIndex L.leftGap)=gramPrevIndex (FiniteDoubleGap.left L) := by
  apply traceNextIndex_injective
  simp only [FiniteDoubleGap.next_old,gram_next_prev,ite_true]

theorem gramCorePathOld_prev_right {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (hne : L.leftGap≠L.rightGap) :
    FiniteDoubleGap.old L (gramPrevIndex L.rightGap)=gramPrevIndex (FiniteDoubleGap.right L) := by
  apply traceNextIndex_injective
  simp only [FiniteDoubleGap.next_old,gram_next_prev,Ne.symm hne,ite_false,ite_true]

/-- Exact literal opposite-endpoint identity; its equal-gap side condition
will be derived from genuine no-backtracking corners in the actual use. -/
theorem gramCorePathChartEndpoint_image {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (s : Fin 2→ Fin 2) (hequal : L.leftGap=L.rightGap → s 0=1 ∧ s 1=0) (j : Fin 2) :
    gramCorePathOldEndpoint L (gramCorePathChartEndpoint L s j)=
      gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv L (.inr j),gramCorePathSidePerm (s j) 1) := by
  rcases endpointChart_fin_two_cases j with rfl|rfl
  · change gramCorePathOldEndpoint L (gramEndpointAtIndex L.leftGap (s 0))=
      gramOppositeEndpoint (FiniteDoubleGap.left L,gramCorePathSidePerm (s 0) 1)
    rcases endpointChart_fin_two_cases (s 0) with h0|h0
    · have hne : L.leftGap≠L.rightGap := by
        intro hg
        have hh := (hequal hg).1
        rw [h0] at hh
        norm_num at hh
      rw [h0]
      simp [gramEndpointAtIndex,gramCorePathOldEndpoint,gramCorePathSidePerm_one,
        gramOppositeEndpoint,FiniteDoubleGap.next_left,hne]
      rfl
    · rw [h0]
      simp [gramEndpointAtIndex,gramCorePathOldEndpoint,gramCorePathSidePerm_one,
        gramOppositeEndpoint]
      change (FiniteDoubleGap.old L (gramPrevIndex L.leftGap),(1 : Fin 2))=
        (gramPrevIndex (FiniteDoubleGap.left L),1)
      rw [gramCorePathOld_prev_left]
  · change gramCorePathOldEndpoint L (gramEndpointAtIndex L.rightGap (s 1))=
      gramOppositeEndpoint (FiniteDoubleGap.right L,gramCorePathSidePerm (s 1) 1)
    rcases endpointChart_fin_two_cases (s 1) with h1|h1
    · rw [h1]
      simp [gramEndpointAtIndex,gramCorePathOldEndpoint,gramCorePathSidePerm_one,
        gramOppositeEndpoint,FiniteDoubleGap.next_right]
      rfl
    · have hne : L.leftGap≠L.rightGap := by
        intro hg
        have hh := (hequal hg).2
        rw [h1] at hh
        norm_num at hh
      rw [h1]
      simp [gramEndpointAtIndex,gramCorePathOldEndpoint,gramCorePathSidePerm_one,
        gramOppositeEndpoint]
      change (FiniteDoubleGap.old L (gramPrevIndex L.rightGap),(1 : Fin 2))=
        (gramPrevIndex (FiniteDoubleGap.right L),1)
      rw [gramCorePathOld_prev_right L hne]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `physical_boundary_mates` -/

section

/-! # Actual opposite mates in physical left/right edge order

The sorted clean boundary is reindexed by the two literal erased edges.
Its index map is a true permutation of Fin 2, so it commutes with exchanging
the two endpoints. The actual opposite-mate theorem therefore retains
physical edge order, without assuming a state-alignment or crossing law.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance physicalBoundaryMateQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

private theorem physicalBoundary_fin_two_cases (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases h : j=0
  · exact Or.inl h
  · right
    apply Fin.ext
    have hn : j.val≠0 := fun hh => h (Fin.ext hh)
    have hj := j.isLt
    omega

private theorem physicalBoundary_fin_two_other (j l : Fin 2) (h : l≠j) :
    l=if j=0 then 1 else 0 := by
  rcases physicalBoundary_fin_two_cases j with rfl|rfl <;>
    rcases physicalBoundary_fin_two_cases l with rfl|rfl <;> simp_all

theorem gramCorePathFreshBoundaryIndex_edge {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (j : Fin 2) :
    (A.endpoint (gramCorePathFreshBoundaryIndex L p W N hN X A j)).1=
      FiniteDoubleGap.edgeEquiv L (.inr j) := by
  unfold gramCorePathFreshBoundaryIndex
  have hc : (gramIntrinsicCleanBlockEdges p N).card=2 := by
    rw [hN,Finset.card_pair (FiniteDoubleGap.left_ne_right L)]
  have he : FiniteDoubleGap.edgeEquiv L (.inr j)∈gramIntrinsicCleanBlockEdges p N := by
    rw [hN]
    rcases physicalBoundary_fin_two_cases j with rfl|rfl
    · rw [FiniteDoubleGap.edgeEquiv_left]
      exact Finset.mem_insert_self _ _
    · rw [FiniteDoubleGap.edgeEquiv_right]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Classical.choose_spec (gramCleanTwoEdgeBoundary_edge_cover p W N hc X A
    (FiniteDoubleGap.edgeEquiv L (.inr j)) he)

theorem gramCorePathFreshBoundary_endpoint {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (j : Fin 2) :
    A.endpoint (gramCorePathFreshBoundaryIndex L p W N hN X A j)=
      (FiniteDoubleGap.edgeEquiv L (.inr j),gramCorePathFreshBoundarySide L p W N hN X A j) :=
  Prod.ext (gramCorePathFreshBoundaryIndex_edge L p W N hN X A j) rfl

theorem gramCorePathFreshBoundaryIndex_injective {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) :
    Function.Injective (gramCorePathFreshBoundaryIndex L p W N hN X A) := by
  intro i j h
  have hh := congrArg (fun t : Fin 2 => (A.endpoint t).1) h
  rw [gramCorePathFreshBoundaryIndex_edge,gramCorePathFreshBoundaryIndex_edge] at hh
  exact Sum.inr.inj ((FiniteDoubleGap.edgeEquiv L).injective hh)

theorem gramCorePathFreshBoundaryIndex_other {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (N : GramIntrinsicCleanBlocks p)
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (X : Quotient p.sample) (A : GramCorePathBoundary p N X) (j : Fin 2) :
    gramCorePathFreshBoundaryIndex L p W N hN X A (if j=0 then 1 else 0)=
      if gramCorePathFreshBoundaryIndex L p W N hN X A j=0 then 1 else 0 := by
  have hj : (if j=0 then (1 : Fin 2) else 0)≠j := by
    rcases physicalBoundary_fin_two_cases j with rfl|rfl <;> norm_num
  apply physicalBoundary_fin_two_other
  exact fun h => hj (gramCorePathFreshBoundaryIndex_injective L p W N hN X A h)

/-- Original W crossing in physical erased-edge order, derived from the
actual sorted boundary permutation and the genuine two-neighbor theorem. -/
theorem gramTwoCleanNeighbors_physical_opposite_mate {k : ℕ} (L : FiniteDoubleGap.Layout k)
    (p : GramWickPattern (k+2)) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
    (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
      {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
    (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
    (A : GramCorePathBoundary p N X) (j u : Fin 2) :
    gramSlotEndpoint (W.val.val (gramEndpointSlot
      (gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv L (.inr j),
        gramCorePathFreshBoundarySide L p W N hN X A j)) u))=
      gramOppositeEndpoint (FiniteDoubleGap.edgeEquiv L (.inr (if j=0 then 1 else 0)),
        gramCorePathFreshBoundarySide L p W N hN X A (if j=0 then 1 else 0)) := by
  have hh := gramTwoCleanNeighbors_opposite_mate_endpoint p W hmin B N hne X hneighbors A
    (gramCorePathFreshBoundaryIndex L p W N hN X A j) u
  rw [←gramCorePathFreshBoundaryIndex_other L p W N hN X A j,
    gramCorePathFreshBoundary_endpoint,gramCorePathFreshBoundary_endpoint] at hh
  exact hh

end EllipsoidFitting.Graph.CompressedLiftGram

end
