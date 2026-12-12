import graph.offdiag.gram.target_aligned_sample_unit
import graph.offdiag.gram.source.interval_phase_geometry
import graph.offdiag.gram.source.gap_successor
import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.ordered.dirty_singleton_family
import graph.offdiag.gram.source.gap_corner_rebuild
import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.ordered.gap_injective

/-!
# Gap inverse

This module collects the following parts, each in its own section:

- `prefix_first_unit`: The first whole offcore sample unit of a source-gap B phase
- `gap_head_rebuild`: A true gap prefix reconstructs through its first canonical unit
- `gap_retained_values`: The literal child gap under an actual after-edge source map
- `gap_inverse`: Every actual chronological source gap has its canonical record
-/

/-! ## `prefix_first_unit` -/

section

/-! # The first whole offcore sample unit of a source-gap B phase

The literal incoming B edge aligns the leading M word. Its first outgoing
edge is again B, and the true B/S phase forces the whole unit to end before
the switching sample. This is an actual original-position parser step,
not a supplied unit chart or reconstruction premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramChronologicalEdgeAt_previous_of_pos {k : ℕ} (hk : 0< k) (a : Fin k)
    (t : ℕ) (ht : 0< t) :
    gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a t) (k-1)=
      gramChronologicalEdgeAt hk a (t-1) := by
  rw [gramChronologicalEdgeAt_add]
  apply Fin.ext
  change (a.val+(t+(k-1)))%k=(a.val+(t-1))%k
  have he : a.val+(t+(k-1))=a.val+(t-1)+k := by omega
  rw [he]
  exact Nat.add_mod_right _ _

theorem exists_gramSourcePrefixFirstUnit_at {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (ha : a∈gramIntrinsicCoreSourcePorts p)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (t : ℕ) (ht0 : 0< t) (htβ : t<β)
    (hin : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (t-1))=
      gramIntrinsicDamagedBlockOfEdge p a) :
    let b := gramChronologicalEdgeAt hk a t
    ∃ I : GramWholeOffcoreSampleInterval p hk b (gramIntrinsicDamagedBlockOfEdge p a),
      I.start=b ∧ I.length+1≤β-t ∧
      gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk b I.length)=
        gramIntrinsicDamagedBlockOfEdge p a := by
  let b := gramChronologicalEdgeAt hk a t
  let B := gramIntrinsicDamagedBlockOfEdge p a
  have hB : GramIntrinsicBridgeCore p (.inr B) := ((mem_gramIntrinsicCoreSourcePorts p a).mp ha).2
  have hS := gramSourceIntervalCorePhaseCut_prefix_sample_offcore p hk v0 a L β hcut t ht0 htβ
  have hnext : nextIndex (gramChronologicalEdgeAt hk a (t-1))=b := by
    rw [gramChronologicalEdgeAt_next]
    change gramChronologicalEdgeAt hk a ((t-1)+1)=gramChronologicalEdgeAt hk a t
    congr 1
    omega
  have hSB : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample b)) (.inr B) := by
    have h : (gramIntrinsicDamagedGraph p).Adj
        (.inl (Quotient.mk p.sample (nextIndex (gramChronologicalEdgeAt hk a (t-1)))))
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a (t-1)))) :=
      (mem_gramActiveSamples p _ _).mpr (gramSampleDegree_target_pos p _ _
        (gramIntrinsicDamagedBlockOfEdge_mem p _))
    rw [hnext,hin] at h
    exact h
  have hbridge : (gramIntrinsicDamagedGraph p).IsBridge s(Sum.inl (Quotient.mk p.sample b),Sum.inr B) := by
    simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p (.inr B)
      (.inl (Quotient.mk p.sample b)) hSB.symm hS
  have hinlocal : gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk b (k-1))=B := by
    change gramIntrinsicDamagedBlockOfEdge p
      (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a t) (k-1))=B
    rw [gramChronologicalEdgeAt_previous_of_pos hk a t ht0]
    exact hin
  let I := gramTargetAlignedWholeSampleInterval p W hk b B hSB hbridge hinlocal
  have hstart : I.start=b := gramTargetAlignedWholeSampleInterval_start p W hk b B hSB hbridge hinlocal
  have hout := I.outgoing_block_of_aligned p W hk b B hSB hB hS hstart
  have htL : t< L := by have := hcut.2.1;omega
  have hchart : gramChronologicalEdgeAt hk b (L-t)=gramChronologicalEdgeAt hk a L := by
    dsimp only [b]
    rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le (Nat.le_of_lt htL)]
  have hML : I.length≤ L-t := by
    by_contra hn
    have hm : L-t< I.length := by omega
    have hmem : gramChronologicalEdgeAt hk a L∈gramLocalCyclicEdges hk I.start (Nat.le_of_lt I.length_lt) := by
      apply Finset.mem_image.mpr
      refine ⟨⟨L-t,hm⟩,Finset.mem_univ _,?_⟩
      change gramChronologicalEdgeAt hk I.start (L-t)=gramChronologicalEdgeAt hk a L
      rw [hstart]
      exact hchart
    have hfar := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ _).mp (I.edges_eq ▸ hmem)
    exact gramIntrinsicFar_not_core p hk (.inr B) (.inl (Quotient.mk p.sample b))
      hSB.symm hB hS _ hfar ((mem_gramIntrinsicCoreSourcePorts p _).mp hend).2
  have hMlt : I.length< L-t := by
    by_contra hn
    have heq : I.length=L-t := by omega
    have hclose : p.sample.r (gramChronologicalEdgeAt hk a L) b := by
      have h := I.closes
      rw [hstart,heq,hchart] at h
      exact h
    apply hS
    rw [←Quotient.sound hclose]
    exact ((mem_gramIntrinsicCoreSourcePorts p _).mp hend).1
  have houtglobal : gramIntrinsicDamagedBlockOfEdge p
      (gramChronologicalEdgeAt hk a (t+I.length))=B := by
    rw [←gramChronologicalEdgeAt_add]
    exact hout
  have hunit : I.length+1≤β-t := by
    have hbefore : t+I.length<β := by
      by_contra hn
      have ho := gramSourceIntervalCorePhaseCut_suffix_block_offcore p hk v0 a L β
        havoid hcut (t+I.length) (by omega) (by omega)
      apply ho
      rw [houtglobal]
      exact hB
    omega
  exact ⟨I,hstart,hunit,hout⟩

/-- The first unit begins immediately after the initial original core edge. -/
theorem exists_gramSourcePrefixFirstUnit {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (ha : a∈gramIntrinsicCoreSourcePorts p)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (hβ : 1<β) :
    let b := gramChronologicalEdgeAt hk a 1
    ∃ I : GramWholeOffcoreSampleInterval p hk b (gramIntrinsicDamagedBlockOfEdge p a),
      I.start=b ∧ I.length+1≤β-1 ∧
      gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk b I.length)=
        gramIntrinsicDamagedBlockOfEdge p a := by
  apply exists_gramSourcePrefixFirstUnit_at p W hk v0 a L β ha hend havoid hcut 1 (by omega) hβ
  simp only [Nat.sub_self,gramChronologicalEdgeAt_zero]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_head_rebuild` -/

section

/-! # A true gap prefix reconstructs through its first canonical unit

The unit, all its original factors, its forced predecessor, and its proper
old minimum are obtained from the actual offcore component. The child is
proved attachment-free before the conditional source-image theorem is
used. No raw reconstruction or old-core stability is a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- This is the decreasing actual head step for the single-gap decoder.
The source-value identity retains all source positions, not just a count. -/
theorem exists_gramSourceGapHead_rebuild {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments A.1=∅)
    (v0 : GramIntrinsicCoreVertex A.1) (a : Fin k) (L β : ℕ)
    (hwrap : a.val+L ≤ k)
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0 < t → t < L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState A.1 hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge A.1 a)
      (Quotient.mk A.1.sample (gramChronologicalEdgeAt hk a L)) β)
    (hβ : 1 < β) :
    ∃ n : ℕ,0 < n ∧ n ≤ β-1 ∧
      ∃ q : ℕ,∃ hq : 0 < q,∃ hlen : q+n=k,∃ j : Fin q,j.val=a.val ∧
        ∃ C : GramCompleteOffcoreUnit n,∃ Q : GramMinimalConfiguration q,
          gramIntrinsicCoreAttachments Q.1=∅ ∧
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedUnitInsert hq j n C Q)=A ∧
          gramIntrinsicCoreSourceValues A.1=
            (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val n) := by
  have hcover := gramPureCore_covered_edges_eq_univ A.1 A.2.val
    (congrArg GramWickPattern.coordinate A.2.property) hk hA
  have hac : a∈gramIntrinsicCoveredEdges A.1 := by rw [hcover];exact Finset.mem_univ _
  obtain ⟨B,_,haB⟩ := Finset.mem_biUnion.mp hac
  have hblock : gramIntrinsicDamagedBlockOfEdge A.1 a=Sum.inl B :=
    gramIntrinsicDamagedBlock_mem_unique A.1 A.2.val a _ _
      (gramIntrinsicDamagedBlockOfEdge_mem A.1 a) haB
  let b := gramChronologicalEdgeAt hk a 1
  have hunit := exists_gramSourcePrefixFirstUnit A.1 A.2.val hk v0 a L β ha hend havoid hcut hβ
  rw [hblock] at hunit
  obtain ⟨I,hstart,hn,hout⟩ := hunit
  have hb : b.val=a.val+1 := by
    change (a.val+1)%k=a.val+1
    exact Nat.mod_eq_of_lt (by have := hcut.2.1;omega)
  have hnb : nextIndex a=b := by
    change nextIndex a=gramChronologicalEdgeAt hk a 1
    simpa only [gramChronologicalEdgeAt_zero] using (gramChronologicalEdgeAt_next hk a 0)
  have hBS : (gramIntrinsicDamagedGraph A.1).Adj
      (.inr (.inl B)) (.inl (Quotient.mk A.1.sample b)) := by
    have h : (gramIntrinsicDamagedGraph A.1).Adj
        (.inl (Quotient.mk A.1.sample (nextIndex a))) (.inr (.inl B)) :=
      (mem_gramActiveSamples A.1 _ _).mpr (gramSampleDegree_target_pos A.1 _ a haB)
    rw [hnb] at h
    exact h.symm
  have hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)) := by
    have h := ((mem_gramIntrinsicCoreSourcePorts A.1 a).mp ha).2
    rw [hblock] at h
    exact h
  have hS := gramSourceIntervalCorePhaseCut_prefix_sample_offcore A.1 hk v0 a L β
    hcut 1 (by omega) hβ
  obtain ⟨q,hq,hlen,j,hj,C,Q,hrec⟩ := exists_gramSourceAlignedUnit_rebuild
    A hk b (by rw [hb];omega) B hBS hB hS I hstart
    (by rw [hb];have := hcut.2.1;omega)
  have hja : j.val=a.val := by change j.val+1=b.val at hj;rw [hb] at hj;omega
  have hU : gramIntrinsicCoreAttachments (gramOrderedUnitInsert hq j (I.length+1) C Q).1=∅ := by
    have hcast : ∀{r s : ℕ} (h : r=s) (U : GramMinimalConfiguration r),
        gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h U).1=∅ →
          gramIntrinsicCoreAttachments U.1=∅ := by
      intro r s h U
      cases h
      exact id
    apply hcast hlen
    rw [hrec]
    exact hA
  have hQ := gramOrderedUnitInsert_attachments_empty_of_output hq j (I.length+1) C Q hU
  refine ⟨I.length+1,by omega,hn,q,hq,hlen,j,hja,C,Q,hQ,hrec,?_⟩
  have hv := congrArg (fun U : GramMinimalConfiguration k => gramIntrinsicCoreSourceValues U.1) hrec
  rw [gramMinimalConfigurationLengthEquiv_sourceValues,
    gramOrderedUnitInsert_sourceValues hq j (I.length+1) C Q hQ,hja] at hv
  exact hv.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_retained_values` -/

section

/-! # The literal child gap under an actual after-edge source map

This finite-position lemma retains both source endpoints and excludes
all interior sources after a positive prefix has been erased. Its source
identity is the one proved for actual UnitInsert, not a count or decoder
hypothesis. Both ordinary and final cyclic gaps are included.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramSourceValue_mem_iff {k : ℕ} (p : GramWickPattern k) (a : Fin k) :
    a.val∈gramIntrinsicCoreSourceValues p ↔ a∈gramIntrinsicCoreSourcePorts p := by
  constructor
  · intro h
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp h
    have he : b=a := Fin.ext hba
    exact he ▸ hb
  · intro h
    exact Finset.mem_image.mpr ⟨a,h,rfl⟩

theorem gramSourceAfterShift_injective (a n : ℕ) : Function.Injective (gramSourceAfterShift a n) := by
  intro x y h
  dsimp only [gramSourceAfterShift] at h
  split_ifs at h <;> omega

/-- Exact source retention for a shorter actual chronological gap. -/
theorem gramSourceGap_after_shift {k q : ℕ}
    (A : GramMinimalConfiguration k) (Q : GramMinimalConfiguration q)
    (hk : 0 < k) (hq : 0 < q) (a : Fin k) (j : Fin q)
    (n L : ℕ) (hlen : q+n=k) (hja : j.val=a.val) (hnL : n < L)
    (hwrap : a.val+L ≤ k)
    (hvalues : gramIntrinsicCoreSourceValues A.1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val n))
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0 < t → t < L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1) :
    j∈gramIntrinsicCoreSourcePorts Q.1 ∧
      j.val+(L-n) ≤ q ∧
      gramChronologicalEdgeAt hq j (L-n)∈gramIntrinsicCoreSourcePorts Q.1 ∧
      (∀t : ℕ,0 < t → t < L-n →
        gramChronologicalEdgeAt hq j t∉gramIntrinsicCoreSourcePorts Q.1) := by
  have hmem (v : ℕ) : v∈gramIntrinsicCoreSourceValues Q.1 ↔
      gramSourceAfterShift a.val n v∈gramIntrinsicCoreSourceValues A.1 := by
    rw [hvalues]
    constructor
    · intro hv
      exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    · intro hv
      obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hv
      exact (gramSourceAfterShift_injective a.val n hxv) ▸ hx
  have haj : gramSourceAfterShift a.val n j.val=a.val := by
    rw [hja]
    exact ite_eq_left le_rfl
  have hj : j∈gramIntrinsicCoreSourcePorts Q.1 := by
    apply (gramSourceValue_mem_iff Q.1 j).mp
    apply (hmem j.val).mpr
    rw [haj]
    exact (gramSourceValue_mem_iff A.1 a).mpr ha
  have hendshift : gramSourceAfterShift a.val n
      (gramChronologicalEdgeAt hq j (L-n)).val=
        (gramChronologicalEdgeAt hk a L).val := by
    change gramSourceAfterShift a.val n ((j.val+(L-n))%q)=(a.val+L)%k
    rw [hja]
    by_cases he : a.val+L=k
    · have hqend : a.val+(L-n)=q := by omega
      rw [hqend,Nat.mod_self,he,Nat.mod_self]
      exact ite_eq_left (Nat.zero_le _)
    · have hlt : a.val+(L-n) < q := by omega
      rw [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (by omega : a.val+L < k)]
      rw [gramSourceAfterShift,ite_eq_right (by omega : ¬a.val+(L-n) ≤ a.val)]
      omega
  refine ⟨hj,by omega,?_,?_⟩
  · apply (gramSourceValue_mem_iff Q.1 _).mp
    apply (hmem _).mpr
    rw [hendshift]
    exact (gramSourceValue_mem_iff A.1 _).mpr hend
  · intro t ht0 ht htmem
    have hshift : gramSourceAfterShift a.val n (gramChronologicalEdgeAt hq j t).val=
        (gramChronologicalEdgeAt hk a (t+n)).val := by
      change gramSourceAfterShift a.val n ((j.val+t)%q)=(a.val+(t+n))%k
      rw [hja,Nat.mod_eq_of_lt (by omega : a.val+t < q),
        Nat.mod_eq_of_lt (by omega : a.val+(t+n) < k)]
      rw [gramSourceAfterShift,ite_eq_right (by omega : ¬a.val+t ≤ a.val)]
      omega
    apply havoid (t+n) (by omega) (by omega)
    apply (gramSourceValue_mem_iff A.1 _).mp
    rw [←hshift]
    exact (hmem _).mp ((gramSourceValue_mem_iff Q.1 _).mpr htmem)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_inverse` -/

section

/-! # Every actual chronological source gap has its canonical record

Strong induction removes the first actual complete unit, or the complete
maximal M corner when the sample phase starts immediately. Source-image
identities prove all child-gap hypotheses. Every decoder equality retains
the original raw configuration and its generated minimum.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem gapInverse_length_empty {r s : ℕ} (h : r=s)
    (U : GramMinimalConfiguration r)
    (hU : gramIntrinsicCoreAttachments (gramMinimalConfigurationLengthEquiv h U).1=∅) :
    gramIntrinsicCoreAttachments U.1=∅ := by
  cases h
  exact hU

/-- A genuine original source gap has an independent chronological list
and one genuine M corner. All factors and the proper old minimum are
constructed, rather than included as hypotheses. -/
theorem exists_gramOriginalSourceGapInsert {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k)
    (hA : gramIntrinsicCoreAttachments A.1=∅)
    (a : Fin k) (L : ℕ) (hL : 0 < L) (hwrap : a.val+L ≤ k)
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0 < t → t < L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1) :
    ∃ q : ℕ,∃ hq : 0 < q,∃ hlen : q+(L-1)=k,∃ i : Fin q,i.val=a.val ∧
      ∃ C : GramIndependentGapDecoration (L-1),∃ Q : GramMinimalConfiguration q,
        gramIntrinsicCoreAttachments Q.1=∅ ∧
        gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i (L-1) C Q)=A ∧
        gramIntrinsicCoreSourceValues A.1=
          (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val (L-1)) := by
  have go (N : ℕ) : ∀{k : ℕ} (A : GramMinimalConfiguration k) (hk : 0 < k),
      gramIntrinsicCoreAttachments A.1=∅ → ∀(a : Fin k) (L : ℕ),0 < L →
      a.val+L ≤ k → a∈gramIntrinsicCoreSourcePorts A.1 →
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 →
      (∀t : ℕ,0 < t → t < L →
        gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1) → L-1=N →
      ∃ q : ℕ,∃ hq : 0 < q,∃ hlen : q+(L-1)=k,∃ i : Fin q,i.val=a.val ∧
        ∃ C : GramIndependentGapDecoration (L-1),∃ Q : GramMinimalConfiguration q,
          gramIntrinsicCoreAttachments Q.1=∅ ∧
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i (L-1) C Q)=A ∧
          gramIntrinsicCoreSourceValues A.1=
            (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val (L-1)) := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro k A hk hA a L hL hwrap ha hend havoid hN
      let v0 : GramIntrinsicCoreVertex A.1 :=
        ⟨.inl (Quotient.mk A.1.sample a),((mem_gramIntrinsicCoreSourcePorts A.1 a).mp ha).1⟩
      obtain ⟨β,hcut,_⟩ := exists_unique_gramSourceIntervalCorePhaseCut
        A.1 hk v0 a L hL ha hend havoid
      by_cases hβ : β=1
      · subst β
        obtain ⟨hq,i,hi,P,Q,hrec⟩ := exists_gramSourceGapCorner_rebuild
          A hk v0 a L hwrap havoid hcut hend
        let C : GramIndependentGapDecoration (L-1) :=
          ⟨⟨0,by omega⟩,gramOrderedUnitListZeroEquiv.symm (),P⟩
        have hQ : gramIntrinsicCoreAttachments Q.1=∅ := by
          apply gramOrderedTreeInsert_attachments_empty_of_output hq (nextIndex i) (L-1) P Q
          apply gapInverse_length_empty (by omega : (k-(L-1))+(L-1)=k)
          rw [hrec]
          exact hA
        refine ⟨k-(L-1),hq,by omega,i,hi,C,Q,hQ,?_,?_⟩
        · have hC : gramOrderedGapInsert hq i (L-1) C Q=
              gramOrderedTreeInsert hq (nextIndex i) (L-1) P Q := by
            simp only [C,gramOrderedGapInsert,Nat.sub_zero,gramOrderedUnitListInsert,
              Nat.add_zero,gramMinimalConfigurationLengthEquiv,Equiv.cast_refl,Equiv.refl_apply]
          rw [hC]
          exact hrec
        · have hv := congrArg
            (fun U : GramMinimalConfiguration k => gramIntrinsicCoreSourceValues U.1) hrec
          rw [gramMinimalConfigurationLengthEquiv_sourceValues,
            gramOrderedTreeInsert_next_sourceValues,hi] at hv
          exact hv.symm
      · have hβpos : 1 < β := by have := hcut.1;omega
        obtain ⟨u,hu,huβ,q,hq,hlen,j,hja,U,Q,hQ,hrec,hvalues⟩ :=
          exists_gramSourceGapHead_rebuild A hk hA v0 a L β hwrap ha hend havoid hcut hβpos
        have huL : u < L := by have := hcut.2.1;omega
        obtain ⟨hj,hwrapQ,hendQ,havoidQ⟩ := gramSourceGap_after_shift A Q hk hq a j u L
          hlen hja huL hwrap hvalues ha hend havoid
        obtain ⟨r,hr,hrlen,i,hi,C,R,hR,hchild,hchildvalues⟩ :=
          ih (L-u-1) (by have := hcut.2.1;omega) Q hq hQ j (L-u) (by omega)
            hwrapQ hj hendQ havoidQ rfl
        have hia : i.val=a.val := hi.trans hja
        rw [hja] at hchildvalues
        obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
        let t := L-(h+1)-1
        have htotal : (h+t)+1=L-1 := by dsimp only [t];omega
        let D : GramIndependentGapDecoration (L-1) :=
          Equiv.cast (congrArg GramIndependentGapDecoration htotal)
            (gramIndependentGapPrepend h t U C)
        have hfinal : r+(L-1)=k := by dsimp only [t] at htotal;omega
        have hfull : gramMinimalConfigurationLengthEquiv hfinal
            (gramOrderedGapInsert hr i (L-1) D R)=A := by
          have hrecord := gapFirst_record_transport htotal hr i
            (gramIndependentGapPrepend h t U C) R
          change gramOrderedGapInsert hr i (L-1) D R=_ at hrecord
          rw [hrecord,gramMinimalConfigurationLengthEquiv_trans,
            gramOrderedGapInsert_prepend,gramMinimalConfigurationLengthEquiv_trans]
          subst q
          have hji : j=Fin.castLE (by omega : r ≤ r+(L-(h+1)-1)) i := Fin.ext hi.symm
          rw [hji,←hchild] at hrec
          exact hrec
        refine ⟨r,hr,hfinal,i,hia,D,R,hR,hfull,?_⟩
        rw [hvalues,hchildvalues,Finset.image_image]
        apply Finset.image_congr
        intro x _
        dsimp only [Function.comp_def,gramSourceAfterShift]
        have hsum : (h+1)+(L-(h+1)-1)=L-1 := by omega
        split_ifs <;> omega
  exact go (L-1) A hk hA a L hL hwrap ha hend havoid rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
