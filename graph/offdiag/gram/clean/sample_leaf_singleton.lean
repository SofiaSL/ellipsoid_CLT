import graph.offdiag.gram.endpoint_slots
import graph.offdiag.gram.intrinsic.far
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Sample leaf singleton

This module collects the following parts, each in its own section:

- `backtrack_singleton`: A clean chronological backtrack isolates its actual sample
- `sample_leaf_singleton`: A sample leaf at a clean block is an original singleton class
-/

/-! ## `backtrack_singleton` -/

section

/-! # A clean chronological backtrack isolates its actual sample

At a sample position whose incoming and outgoing original edges lie in
one intrinsic clean twin block, those two literal endpoints exhaust the
block's degree-two endpoint fiber. The actual original Wick mates therefore
cannot leave that sample position. In a generated minimum this makes its
sample class a singleton, and its full incidence-graph degree is one.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cleanBacktrackQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The literal sample position, before quotienting sample labels. -/
def gramSampleEndpointIndex {k : ℕ} (a : GramSampleEndpoint k) : Fin k :=
  if a.2=0 then a.1 else nextIndex a.1

@[simp] theorem gramSampleEndpointClass_index {k : ℕ} (p : GramWickPattern k)
    (a : GramSampleEndpoint k) :
    gramSampleEndpointClass p a=Quotient.mk p.sample (gramSampleEndpointIndex a) := by
  unfold gramSampleEndpointClass gramSampleEndpointIndex
  split_ifs <;> rfl

@[simp] theorem gramSlotEndpoint_index {k : ℕ} (x : GramWickSlot k) :
    gramSampleEndpointIndex (gramSlotEndpoint x)=gramFactorSample x.1 := by
  rcases x with ⟨⟨e,u⟩,r⟩
  fin_cases u <;> rfl

/-- There are precisely two original endpoint occurrences at a literal
sample position, even if its incoming edge equals its outgoing edge. -/
theorem gramSampleEndpoint_cases_of_index_eq {k : ℕ} (i : Fin k)
    (a : GramSampleEndpoint k) (ha : gramSampleEndpointIndex a=i) :
    a=(i,0) ∨ a=(gramPrevIndex i,1) := by
  rcases a with ⟨e,s⟩
  fin_cases s
  · left
    change e=i at ha
    exact Prod.ext ha rfl
  · right
    change nextIndex e=i at ha
    exact Prod.ext (traceNextIndex_injective (ha.trans (gram_next_prev i).symm)) rfl

/-- The two chronological endpoints exhaust the actual clean incidence
fiber; no global injectivity or graph-degree hypothesis is supplied. -/
theorem gramIntrinsicCleanBlock_backtrack_endpoints {k : ℕ} (p : GramWickPattern k)
    (i : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hout : i∈gramIntrinsicCleanBlockEdges p B)
    (hin : gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B)
    (a : GramSampleEndpoint k) (he : a.1∈gramIntrinsicCleanBlockEdges p B)
    (hs : gramSampleEndpointClass p a=Quotient.mk p.sample i) :
    a=(i,0) ∨ a=(gramPrevIndex i,1) := by
  let F := Finset.univ.filter (fun z : GramSampleEndpoint k =>
    z.1∈gramIntrinsicCleanBlockEdges p B ∧ gramSampleEndpointClass p z=Quotient.mk p.sample i)
  have hcard : F.card≤2 := by
    rw [gramSampleEndpointFiber_card]
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B (Quotient.mk p.sample i) with h|h <;>
      rw [h]; omega
  have hne : (i,(0 : Fin 2))≠(gramPrevIndex i,(1 : Fin 2)) := by
    intro h
    have hh := congrArg Prod.snd h
    norm_num at hh
  have hsub : ({(i,0),(gramPrevIndex i,1)} : Finset (GramSampleEndpoint k))⊆F := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hout,by simp [gramSampleEndpointClass]⟩
    · have hz' := Finset.mem_singleton.mp hz
      subst z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hin,by simp [gramSampleEndpointClass]⟩
  have hF : ({(i,0),(gramPrevIndex i,1)} : Finset (GramSampleEndpoint k))=F :=
    Finset.eq_of_subset_of_card_le hsub (by simpa only [Finset.card_pair hne] using hcard)
  have ha : a∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hs⟩
  rw [←hF] at ha
  simpa only [Finset.mem_insert,Finset.mem_singleton] using ha

/-- This is the original raw mate, not a newly chosen local matching. -/
theorem gramIntrinsicCleanBlock_backtrack_mate_sample {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hout : i∈gramIntrinsicCleanBlockEdges p B)
    (hin : gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B)
    (x : GramWickSlot k) (hx : gramFactorSample x.1=i) :
    gramFactorSample (W.val.val x).1=i := by
  have hxe : x.1.1∈gramIntrinsicCleanBlockEdges p B := by
    change (gramSlotEndpoint x).1∈gramIntrinsicCleanBlockEdges p B
    rcases gramSampleEndpoint_cases_of_index_eq i (gramSlotEndpoint x)
      (by simpa only [gramSlotEndpoint_index] using hx) with h|h
    · rw [h];exact hout
    · rw [h];exact hin
  have hye := gramIntrinsicCleanBlockEdges_mate_mem p W B x hxe
  have hys : gramSampleEndpointClass p (gramSlotEndpoint (W.val.val x))=Quotient.mk p.sample i := by
    rw [gramSlotEndpoint_sample_class]
    have hh := congrArg Prod.fst (W.property x)
    change Quotient.mk p.sample (gramFactorSample (W.val.val x).1)=
      Quotient.mk p.sample (gramFactorSample x.1) at hh
    exact hh.trans (congrArg (Quotient.mk p.sample) hx)
  have hy := gramIntrinsicCleanBlock_backtrack_endpoints p i B hout hin
    (gramSlotEndpoint (W.val.val x)) hye hys
  have hi : gramSampleEndpointIndex (gramSlotEndpoint (W.val.val x))=i := by
    rcases hy with h|h
    · rw [h];rfl
    · rw [h]
      simp [gramSampleEndpointIndex]
  simpa only [gramSlotEndpoint_index] using hi

/-- Generated sample relations cannot join the backtracking literal sample
to any other position. The minimum assumption is the actual EqvGen kernel. -/
theorem gramIntrinsicCleanBlock_backtrack_sample_singleton {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (i : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hout : i∈gramIntrinsicCleanBlockEdges p B)
    (hin : gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B) :
    ∀ j,p.sample.r i j → j=i := by
  have hker : gramSampleSetoid W.val≤ Setoid.ker (fun j : Fin k => j=i) := by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | mate x =>
      apply propext
      constructor
      · intro hx
        have hh := gramIntrinsicCleanBlock_backtrack_mate_sample p W i B hout hin (W.val.val x) hx
        rw [W.val.property.1 x] at hh
        exact hh
      · exact gramIntrinsicCleanBlock_backtrack_mate_sample p W i B hout hin x
  have hs : gramSampleSetoid W.val=p.sample := congrArg GramWickPattern.sample hmin
  intro j hj
  have he : (i=i)=(j=i) := hker (by rwa [hs])
  exact he.mp rfl

/-- A singleton sample with both chronological edges in this clean block
has exactly that block as its full incidence neighbor. -/
theorem gramIntrinsicCleanBlock_singleton_sample_neighbors {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (i : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hout : i∈gramIntrinsicCleanBlockEdges p B)
    (hin : gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B)
    (hsingle : ∀ j,p.sample.r i j → j=i) :
    (gramIntrinsicDamagedGraph p).neighborFinset (Sum.inl (Quotient.mk p.sample i))=
      {Sum.inr (Sum.inl B)} := by
  classical
  ext z
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
  cases z with
  | inl S => simp [gramIntrinsicDamagedGraph]
  | inr D =>
    constructor
    · intro hD
      change Quotient.mk p.sample i∈gramIntrinsicDamagedBlockSamples p D at hD
      have hpos := (mem_gramActiveSamples p (gramIntrinsicDamagedBlockEdges p D) _).mp hD
      have hf : (Finset.univ.filter (fun a : GramSampleEndpoint k =>
          a.1∈gramIntrinsicDamagedBlockEdges p D ∧
            gramSampleEndpointClass p a=Quotient.mk p.sample i)).Nonempty := by
        apply Finset.card_pos.mp
        rw [gramSampleEndpointFiber_card]
        exact hpos
      obtain ⟨a,ha⟩ := hf
      have ha' := (Finset.mem_filter.mp ha).2
      have hai : gramSampleEndpointIndex a=i :=
        hsingle _ (p.sample.symm (Quotient.exact (by
          simpa only [gramSampleEndpointClass_index] using ha'.2)))
      have haB : a.1∈gramIntrinsicCleanBlockEdges p B := by
        rcases gramSampleEndpoint_cases_of_index_eq i a hai with h|h
        · rw [h];exact hout
        · rw [h];exact hin
      exact congrArg Sum.inr (gramIntrinsicDamagedBlock_mem_unique p W a.1 D (Sum.inl B) ha'.1 haB)
    · intro hD
      have hD' : D=Sum.inl B := Sum.inr.inj hD
      subst D
      exact (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_source_pos p _ i hout)

theorem gramIntrinsicCleanBlock_backtrack_sample_degree_one {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (i : Fin k) (B : GramIntrinsicCleanBlocks p)
    (hout : i∈gramIntrinsicCleanBlockEdges p B)
    (hin : gramPrevIndex i∈gramIntrinsicCleanBlockEdges p B) :
    (gramIntrinsicDamagedGraph p).degree (Sum.inl (Quotient.mk p.sample i))=1 := by
  rw [←SimpleGraph.card_neighborFinset_eq_degree,
    gramIntrinsicCleanBlock_singleton_sample_neighbors p W i B hout hin
      (gramIntrinsicCleanBlock_backtrack_sample_singleton p W hmin i B hout hin),Finset.card_singleton]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `sample_leaf_singleton` -/

section

/-! # A sample leaf at a clean block is an original singleton class -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof
noncomputable local instance cleanLeafQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _

 theorem gramIntrinsicCleanSampleLeaf_positions_card {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (B : GramIntrinsicCleanBlocks p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl S) (.inr (.inl B)))
    (hdeg : (gramIntrinsicDamagedGraph p).degree (.inl S)=1) :
    (gramSamplePositions p S).card=1 := by
  classical
  have hu := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hsum : (∑ b : GramIntrinsicDamagedBlock p,
      gramSampleDegree p (gramIntrinsicDamagedBlockEdges p b) S)=
      gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S := by
    apply Finset.sum_eq_single (Sum.inl B)
    · intro b _ hb
      apply Nat.eq_zero_of_not_pos
      intro hpos
      have hbs : (gramIntrinsicDamagedGraph p).Adj (.inl S) (.inr b) :=
        (mem_gramActiveSamples p _ _).mpr hpos
      exact hb (Sum.inr.inj (hu.unique hbs hSB))
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hpos : 0< gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S :=
    (mem_gramActiveSamples p _ _).mp hSB
  have htwo : gramSampleDegree p (gramIntrinsicCleanBlockEdges p B) S=2 := by
    rcases gramIntrinsicCleanBlockEdges_degree_zero_or_two p B S with h|h
    · omega
    · exact h
  have h := sum_gramIntrinsicBlock_sample_degree p W S
  rw [hsum,htwo,gramSampleDegree_univ_eq_twice_positions] at h
  omega

/-- The terminal branch case supplies the exact original singleton
predicate needed by original raw-mate erasure, at its actual position. -/
 theorem gramIntrinsicCleanSampleLeaf_original_singleton {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (S : Quotient p.sample) (B : GramIntrinsicCleanBlocks p)
    (hSB : (gramIntrinsicDamagedGraph p).Adj (.inl S) (.inr (.inl B)))
    (hdeg : (gramIntrinsicDamagedGraph p).degree (.inl S)=1) :
    ∃ i : Fin k,Quotient.mk p.sample i=S ∧ ∀j,p.sample.r i j → j=i := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (gramIntrinsicCleanSampleLeaf_positions_card p W S B hSB hdeg)
  have hS : Quotient.mk p.sample i=S := by
    apply (mem_gramSamplePositions p S i).mp
    rw [hi]
    exact Finset.mem_singleton_self _
  refine ⟨i,hS,?_⟩
  intro j hij
  have hj : j∈gramSamplePositions p S :=
    (mem_gramSamplePositions p S j).mpr ((Quotient.sound hij).symm.trans hS)
  rw [hi] at hj
  exact Finset.mem_singleton.mp hj

end EllipsoidFitting.Graph.CompressedLiftGram

end
