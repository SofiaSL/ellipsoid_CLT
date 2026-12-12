import graph.offdiag.gram.general
import graph.offdiag.gram.source.interval_phase_geometry
import graph.offdiag.gram.source.gap_inverse
import graph.offdiag.gram.source.gap_successor
import graph.offdiag.gram.marked.dirty_boundary_pivot
import graph.offdiag.gram.ordered.dirty_singleton_family
import graph.offdiag.gram.ordered.decoration_covered_transport
import graph.offdiag.gram.source.gap_corner_rebuild
import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.rooted.source_prefix
import graph.offdiag.gram.decoration_retained_coverage

/-!
# Prefix decoder exists

This module collects the following parts, each in its own section:

- `source_gap_phase`: A dirty original source gap has no offcore-sample unit phase
- `source_gap_head`: The actual first head of an arbitrary marked source gap
- `dirty_boundary_erasure`: The genuine dirty boundary erasure chart
- `source_gap_values`: Reflected selected coverage and actual marked head source values
- `source_gap_inverse`: The actual original single-source gap of an arbitrary marked word
- `prefix_decoder_exists`: Whole original rooted source-gap coverage for arbitrary actual cores
-/

/-! ## `source_gap_phase` -/

section

/-! # A dirty original source gap has no offcore-sample unit phase

A positive B-phase contains a genuine offcore sample immediately after
its first source edge. Every adjacent dirty block would force that sample
into the protected core, so this phase derives an actual clean block.
No empty-attachment premise or independent kind bit is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
variable (hmin : gramMinimalPattern W=p) (hk : 0< k)
variable (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
variable (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
  (gramIntrinsicDamagedBlockOfEdge p a)
  (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
include W hmin hk v0 L hcut

 theorem gramMarkedSourceGap_prefix_block_clean (hβ : 1<β) :
    ∃ B : GramIntrinsicCleanBlocks p,
      gramIntrinsicDamagedBlockOfEdge p a=.inl B ∧ a∈gramIntrinsicCleanBlockEdges p B := by
  have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
    congrArg GramWickPattern.coordinate hmin
  have hnext : nextIndex a=gramChronologicalEdgeAt hk a 1 := by
    simpa only [gramChronologicalEdgeAt_zero] using gramChronologicalEdgeAt_next hk a 0
  have hBS : (gramIntrinsicDamagedGraph p).Adj (.inr (gramIntrinsicDamagedBlockOfEdge p a))
      (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a 1))) := by
    have h : (gramIntrinsicDamagedGraph p).Adj
        (.inl (Quotient.mk p.sample (nextIndex a))) (.inr (gramIntrinsicDamagedBlockOfEdge p a)) :=
      (mem_gramActiveSamples p _ _).mpr
        (gramSampleDegree_target_pos p _ a (gramIntrinsicDamagedBlockOfEdge_mem p a))
    rw [hnext] at h
    exact h.symm
  have hS := gramSourceIntervalCorePhaseCut_prefix_sample_offcore p hk v0 a L β hcut 1 (by omega) hβ
  obtain ⟨B,hB⟩ := gramIntrinsicCore_block_offsample_is_clean p W hcoord hk
    (gramIntrinsicDamagedBlockOfEdge p a)
    (Quotient.mk p.sample (gramChronologicalEdgeAt hk a 1)) hBS hS
  refine ⟨B,hB,?_⟩
  have hm := gramIntrinsicDamagedBlockOfEdge_mem p a
  rw [hB] at hm
  exact hm

 theorem gramMarkedSourceGap_prefix_source_covered (hβ : 1<β) :
    a∈gramIntrinsicCoveredEdges p := by
  obtain ⟨B,_,haB⟩ := gramMarkedSourceGap_prefix_block_clean p W hmin hk v0 a L β hcut hβ
  exact Finset.mem_biUnion.mpr ⟨B,Finset.mem_univ _,haB⟩

/-- Every source permits the corner-leading phase; an actual uncovered
source has exactly that phase and cannot start a unit list. -/
theorem gramMarkedSourceGap_not_covered_forces_corner
    (hdirty : a∉gramIntrinsicCoveredEdges p) : β=1 := by
  have hp := hcut.1
  by_contra hn
  have hβ : 1<β := by omega
  exact hdirty (gramMarkedSourceGap_prefix_source_covered p W hmin hk v0 a L β hcut hβ)

 theorem gramMarkedSourceGap_dirty_forces_corner
    (hdirty : a∈gramIntrinsicDirtyOriginalEdges p) : β=1 := by
  exact gramMarkedSourceGap_not_covered_forces_corner p W hmin hk v0 a L β hcut
    (Finset.mem_sdiff.mp hdirty).2

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_gap_head` -/

section

/-! # The actual first head of an arbitrary marked source gap

The true B-phase derives a clean initial block. The existing literal
aligned inverse then constructs its actual leading word, fresh orientation,
and proper old minimum. No empty attachment set, old minimum or desired
reconstruction is supplied. Source and enriched-map transport are separate
subsequent consequences of the actual selected-cover reflection.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem exists_gramMarkedSourceGapHead_rebuild {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex A.1) (a : Fin k) (L β : ℕ)
    (hwrap : a.val+L≤ k)
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState A.1 hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge A.1 a)
      (Quotient.mk A.1.sample (gramChronologicalEdgeAt hk a L)) β)
    (hβ : 1<β) :
    ∃ n : ℕ,0< n ∧ n≤β-1 ∧
      ∃ q : ℕ,∃ hq : 0< q,∃ hlen : q+n=k,∃ j : Fin q,j.val=a.val ∧
        ∃ C : GramCompleteOffcoreUnit n,∃ Q : GramMinimalConfiguration q,
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedUnitInsert hq j n C Q)=A ∧
          gramDimensionDeficit A.1=gramDimensionDeficit Q.1 := by
  obtain ⟨B,hblock,haB⟩ := gramMarkedSourceGap_prefix_block_clean A.1 A.2.val A.2.property
    hk v0 a L β hcut hβ
  let b := gramChronologicalEdgeAt hk a 1
  have hunit := exists_gramSourcePrefixFirstUnit A.1 A.2.val hk v0 a L β ha hend havoid hcut hβ
  rw [hblock] at hunit
  obtain ⟨I,hstart,hn,hout⟩ := hunit
  have hb : b.val=a.val+1 := by
    change (a.val+1)%k=a.val+1
    exact Nat.mod_eq_of_lt (by have := hcut.2.1;omega)
  have hnb : nextIndex a=b := by
    change nextIndex a=gramChronologicalEdgeAt hk a 1
    simpa only [gramChronologicalEdgeAt_zero] using gramChronologicalEdgeAt_next hk a 0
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
  have hS := gramSourceIntervalCorePhaseCut_prefix_sample_offcore A.1 hk v0 a L β hcut
    1 (by omega) hβ
  obtain ⟨q,hq,hlen,j,hj,C,Q,hrec⟩ := exists_gramSourceAlignedUnit_rebuild
    A hk b (by rw [hb];omega) B hBS hB hS I hstart
    (by rw [hb];have := hcut.2.1;omega)
  have hja : j.val=a.val := by change j.val+1=b.val at hj;rw [hb] at hj;omega
  refine ⟨I.length+1,by omega,hn,q,hq,hlen,j,hja,C,Q,hrec,?_⟩
  have hd := congrArg (fun U : GramMinimalConfiguration k => gramDimensionDeficit U.1) hrec
  rw [gramMinimalConfigurationLengthEquiv_deficit,gramOrderedUnitInsert_deficit] at hd
  exact hd.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_boundary_erasure` -/

section

/-! # The genuine dirty boundary erasure chart

Every datum is computed from the supplied original tagged minimum. The
proper old word, orientation, original mate rebuild, finite weight and
unique old tag are proved using the real long-component singleton chart.
No raw-output representation or generated-kernel premise is supplied.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n : ℕ} (A : GramMinimalConfiguration (n+2))
variable (hfull : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v)
variable (z : GramIntrinsicTaggedCorePort A.1)
variable (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges A.1)
variable (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge A.1
  (gramIntrinsicCoreBoundarySegmentProjection A.1 (gramIntrinsicTaggedCorePortBoundary A.1 z))))
local notation "D" => gramMarkedDirtyBoundaryPivot
  (Sigma.fst A) (Subtype.val (Sigma.snd A)) hfull z hd hlong
include A hfull z hd hlong

noncomputable def gramMarkedDirtyBoundaryErased : GramMinimalConfiguration (n+1) :=
  ⟨gramCyclicSingletonErasedPattern A.1 A.2.val (D).index (D).singleton,
    gramCyclicSingletonErasedPairing A.1 A.2.val (D).index (D).singleton,rfl⟩

noncomputable def gramMarkedDirtyBoundaryOrientation : Equiv.Perm (Fin 2) :=
  gramCyclicSingletonErasureOrientation A.1 A.2.val (D).index (D).singleton

 theorem gramMarkedDirtyBoundaryErased_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1 :=
  gramCyclicDirtySingletonErased_last_dirty A.1 A.2.val (D).index (D).singleton (GramDirtyLongStripPivot.outgoing_noncovered D A.2.val A.2.property)

 theorem gramMarkedDirtyBoundaryErased_nonloop :
    ¬(gramMarkedDirtyBoundaryErased A hfull z hd hlong).1.sample.r
      (Fin.last n) (nextIndex (Fin.last n)) := by
  intro h
  apply (GramDirtyLongStripPivot.erased_nonloop D A.2.val hfull hlong)
  rw [nextIndex_last] at h
  exact Quotient.sound h

 theorem gramMarkedDirtyBoundaryErased_all_core :
    ∀v : GramIntrinsicDamagedVertex (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1,
      GramIntrinsicBridgeCore (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1 v :=
  (D).erased_all_core A.2.val A.2.property hfull hlong

/-- Reinsert the actual recovered mate orientation and undo the actual
singleton chart to recover every original colored mate. -/
 theorem gramMarkedDirtyBoundaryErased_raw_rebuild :
    gramRawPairingReindex
      (gramFreshInsert n (gramMarkedDirtyBoundaryOrientation A hfull z hd hlong)
        (gramMinimalConfigurationRaw (gramMarkedDirtyBoundaryErased A hfull z hd hlong)))
      (gramSingletonRotation (D).index).symm=gramMinimalConfigurationRaw A :=
  gramCyclicSingletonErasedRaw_reinsert A.1 A.2.val (D).index (D).singleton

 theorem gramMarkedDirtyBoundaryErased_deficit :
    gramDimensionDeficit (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1=
      gramDimensionDeficit A.1 :=
  (gramCyclicSingletonErasedPattern_deficit A.1 A.2.val (D).index (D).singleton A.2.property).symm

 theorem gramMarkedDirtyBoundaryErased_weight (d m : ℕ) :
    gramMinimalColorWeight A d m=((m : ℝ)*(d : ℝ)⁻¹^2)*
      gramMinimalColorWeight (gramMarkedDirtyBoundaryErased A hfull z hd hlong) d m := by
  rw [gramMinimalColorWeight_eq_generated,gramMinimalColorWeight_eq_generated]
  exact gramCyclicSingletonErased_weight A.1 A.2.val (D).index (D).singleton A.2.property d m

noncomputable def gramMarkedDirtyBoundaryErasedTagEquiv :
    GramIntrinsicTaggedCorePort (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1 ≃
      GramIntrinsicTaggedCorePort A.1 :=
  (gramCyclicDirtySingletonErasedTaggedPortEquiv A.1 A.2.val (D).index (D).singleton (GramDirtyLongStripPivot.outgoing_noncovered D A.2.val A.2.property) (GramDirtyLongStripPivot.erased_nonloop D A.2.val hfull hlong)).trans
    (gramTaggedPatternEquiv A.2.property)

/-- The old tag is the actual inverse of the supplied original tag.
There is no separately stored endpoint selector. -/
noncomputable def gramMarkedDirtyBoundaryErasedRootTag :
    GramIntrinsicTaggedCorePort (gramMarkedDirtyBoundaryErased A hfull z hd hlong).1 :=
  (gramMarkedDirtyBoundaryErasedTagEquiv A hfull z hd hlong).symm z

 theorem gramMarkedDirtyBoundaryErasedRootTag_rebuild :
    gramMarkedDirtyBoundaryErasedTagEquiv A hfull z hd hlong
      (gramMarkedDirtyBoundaryErasedRootTag A hfull z hd hlong)=z :=
  (gramMarkedDirtyBoundaryErasedTagEquiv A hfull z hd hlong).apply_symm_apply z

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_gap_values` -/

section

/-! # Reflected selected coverage and actual marked head source values

The old selected edge is proved covered from its literal retained output,
before the conditional forward source theorem is invoked. These identities
retain arbitrary actual attachment sets; no pure-cycle premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramMarkedUnitRebuild_selected_covered_iff {k q n : ℕ}
    (A : GramMinimalConfiguration k) (a : Fin k) (hq : 0< q) (i : Fin q)
    (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (hlen : q+n=k) (hia : i.val=a.val)
    (hrec : gramMinimalConfigurationLengthEquiv hlen (gramOrderedUnitInsert hq i n C Q)=A) :
    a∈gramIntrinsicCoveredEdges A.1 ↔ i∈gramIntrinsicCoveredEdges Q.1 := by
  have he : a=Fin.cast hlen (Fin.castLE (by omega : q≤ q+n) i) := Fin.ext hia.symm
  rw [←hrec,he]
  exact (gramMinimalConfigurationLengthEquiv_covered_iff hlen
    (gramOrderedUnitInsert hq i n C Q) (Fin.castLE (by omega : q≤ q+n) i)).trans
      (gramOrderedUnitInsert_selected_covered_iff hq i n C Q)

theorem gramMarkedGapRebuild_selected_covered_iff {k q n : ℕ}
    (A : GramMinimalConfiguration k) (a : Fin k) (hq : 0< q) (i : Fin q)
    (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hlen : q+n=k) (hia : i.val=a.val)
    (hrec : gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i n C Q)=A) :
    a∈gramIntrinsicCoveredEdges A.1 ↔ i∈gramIntrinsicCoveredEdges Q.1 := by
  have he : a=Fin.cast hlen (Fin.castLE (by omega : q≤ q+n) i) := Fin.ext hia.symm
  rw [←hrec,he]
  exact (gramMinimalConfigurationLengthEquiv_covered_iff hlen
    (gramOrderedGapInsert hq i n C Q) (Fin.castLE (by omega : q≤ q+n) i)).trans
      (gramOrderedGapInsert_selected_covered_iff hq i n C Q)

/-- The genuine first complete unit of a marked source gap has a proper
old minimum, a genuinely covered selected old edge, and its exact original
source-value image. Coverage is derived from the actual reconstruction. -/
theorem exists_gramMarkedSourceGapHead_source {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex A.1) (a : Fin k) (L β : ℕ)
    (hwrap : a.val+L≤ k)
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState A.1 hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge A.1 a)
      (Quotient.mk A.1.sample (gramChronologicalEdgeAt hk a L)) β)
    (hβ : 1<β) :
    ∃ n : ℕ,0< n ∧ n≤β-1 ∧
      ∃ q : ℕ,∃ hq : 0< q,∃ hlen : q+n=k,∃ j : Fin q,j.val=a.val ∧
        ∃ C : GramCompleteOffcoreUnit n,∃ Q : GramMinimalConfiguration q,
          j∈gramIntrinsicCoveredEdges Q.1 ∧
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedUnitInsert hq j n C Q)=A ∧
          gramIntrinsicCoreSourceValues A.1=
            (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val n) ∧
          gramDimensionDeficit A.1=gramDimensionDeficit Q.1 := by
  obtain ⟨n,hn,hnβ,q,hq,hlen,j,hja,C,Q,hrec,hδ⟩ :=
    exists_gramMarkedSourceGapHead_rebuild A hk v0 a L β hwrap ha hend havoid hcut hβ
  have hac := gramMarkedSourceGap_prefix_source_covered A.1 A.2.val A.2.property
    hk v0 a L β hcut hβ
  have hQ := (gramMarkedUnitRebuild_selected_covered_iff A a hq j C Q hlen hja hrec).mp hac
  refine ⟨n,hn,hnβ,q,hq,hlen,j,hja,C,Q,hQ,hrec,?_,hδ⟩
  have hv := congrArg (fun U : GramMinimalConfiguration k => gramIntrinsicCoreSourceValues U.1) hrec
  rw [gramMinimalConfigurationLengthEquiv_sourceValues,
    gramOrderedUnitInsert_sourceValues_of_covered hq j n C Q hQ,hja] at hv
  exact hv.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_gap_inverse` -/

section

/-! # The actual original single-source gap of an arbitrary marked word

Strong induction removes genuine complete offcore units and the genuine
sample corner. The terminal retained source determines whether the unit
list may be nonempty: an actual dirty source forces its length to zero.
All original raw mates, source values and the numerical deficit are
retained. No empty-attachment or global independent-family premise occurs.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem markedGapInverse_record_transport {s t q : ℕ} (h : s=t)
    (hq : 0< q) (i : Fin q) (C : GramIndependentGapDecoration s)
    (Q : GramMinimalConfiguration q) :
    gramOrderedGapInsert hq i t (Equiv.cast (congrArg GramIndependentGapDecoration h) C) Q=
      gramMinimalConfigurationLengthEquiv (congrArg (fun n : ℕ => q+n) h)
        (gramOrderedGapInsert hq i s C Q) := by
  cases h
  rfl

/-- Every actual original source gap has its literal independent gap
record and a proper retained minimum. At a dirty terminal source only the
corner-leading factor is allowed; this restriction is proved from the
actual source, rather than supplied as an independent status bit. -/
theorem exists_gramOriginalMarkedSourceGapInsert {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k)
    (a : Fin k) (L : ℕ) (hL : 0< L) (hwrap : a.val+L≤ k)
    (ha : a∈gramIntrinsicCoreSourcePorts A.1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1) :
    ∃ q : ℕ,∃ hq : 0< q,∃ hlen : q+(L-1)=k,∃ i : Fin q,i.val=a.val ∧
      ∃ C : GramIndependentGapDecoration (L-1),∃ Q : GramMinimalConfiguration q,
        gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i (L-1) C Q)=A ∧
        gramIntrinsicCoreSourceValues A.1=
          (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val (L-1)) ∧
        gramDimensionDeficit A.1=gramDimensionDeficit Q.1 ∧
        (a∈gramIntrinsicCoveredEdges A.1 ↔ i∈gramIntrinsicCoveredEdges Q.1) ∧
        (i∈gramIntrinsicDirtyOriginalEdges Q.1 → C.1.val=0) := by
  have go (N : ℕ) : ∀{k : ℕ} (A : GramMinimalConfiguration k) (hk : 0< k),
      ∀(a : Fin k) (L : ℕ),0< L → a.val+L≤ k →
      a∈gramIntrinsicCoreSourcePorts A.1 →
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 →
      (∀t : ℕ,0< t → t< L →
        gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1) → L-1=N →
      ∃ q : ℕ,∃ hq : 0< q,∃ hlen : q+(L-1)=k,∃ i : Fin q,i.val=a.val ∧
        ∃ C : GramIndependentGapDecoration (L-1),∃ Q : GramMinimalConfiguration q,
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedGapInsert hq i (L-1) C Q)=A ∧
          gramIntrinsicCoreSourceValues A.1=
            (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift a.val (L-1)) ∧
          (a∉gramIntrinsicCoveredEdges A.1 → C.1.val=0) := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro k A hk a L hL hwrap ha hend havoid hN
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
        refine ⟨k-(L-1),hq,by omega,i,hi,C,Q,?_,?_,?_⟩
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
        · intro _
          rfl
      · have hβpos : 1<β := by have := hcut.1;omega
        obtain ⟨u,hu,huβ,q,hq,hlen,j,hja,U,Q,hQcover,hrec,hvalues,_⟩ :=
          exists_gramMarkedSourceGapHead_source A hk v0 a L β hwrap ha hend havoid hcut hβpos
        have huL : u< L := by have := hcut.2.1;omega
        obtain ⟨hj,hwrapQ,hendQ,havoidQ⟩ := gramSourceGap_after_shift A Q hk hq a j u L
          hlen hja huL hwrap hvalues ha hend havoid
        obtain ⟨r,hr,hrlen,i,hi,C,R,hchild,hchildvalues,_⟩ :=
          ih (L-u-1) (by have := hcut.2.1;omega) Q hq j (L-u) (by omega)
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
          have hrecord := markedGapInverse_record_transport htotal hr i
            (gramIndependentGapPrepend h t U C) R
          change gramOrderedGapInsert hr i (L-1) D R=_ at hrecord
          rw [hrecord,gramMinimalConfigurationLengthEquiv_trans,
            gramOrderedGapInsert_prepend,gramMinimalConfigurationLengthEquiv_trans]
          subst q
          have hji : j=Fin.castLE (by omega : r≤ r+(L-(h+1)-1)) i := Fin.ext hi.symm
          rw [hji,←hchild] at hrec
          exact hrec
        refine ⟨r,hr,hfinal,i,hia,D,R,hfull,?_,?_⟩
        · rw [hvalues,hchildvalues,Finset.image_image]
          apply Finset.image_congr
          intro x _
          dsimp only [Function.comp_def,gramSourceAfterShift]
          have hsum : (h+1)+(L-(h+1)-1)=L-1 := by omega
          split_ifs <;> omega
        · intro hd
          exact False.elim (hd (gramMarkedSourceGap_prefix_source_covered A.1 A.2.val
            A.2.property hk v0 a L β hcut hβpos))
  obtain ⟨q,hq,hlen,i,hi,C,Q,hrec,hvalues,hzero⟩ :=
    go (L-1) A hk a L hL hwrap ha hend havoid rfl
  have hcov := gramMarkedGapRebuild_selected_covered_iff A a hq i C Q hlen hi hrec
  refine ⟨q,hq,hlen,i,hi,C,Q,hrec,hvalues,?_,hcov,?_⟩
  · have hd := congrArg (fun U : GramMinimalConfiguration k => gramDimensionDeficit U.1) hrec
    rw [gramMinimalConfigurationLengthEquiv_deficit,gramOrderedGapInsert_deficit] at hd
    exact hd.symm
  · intro hd
    apply hzero
    intro hac
    exact (Finset.mem_sdiff.mp hd).2 (hcov.mp hac)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `prefix_decoder_exists` -/

section

/-! # Whole original rooted source-gap coverage for arbitrary actual cores

The original source rank controls a terminating sequence of genuine gap
erasures. Its terminal is an actual all-core generated minimum, with its
full original raw word. Enriched attachments need not be empty and the
source count need not be even. This establishes actual coverage only;
independent admissible fibers and literal mark transports remain separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 abbrev GramActualAllCoreConfiguration (q : ℕ) :=
  {B : GramMinimalConfiguration q // ∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v}

 noncomputable instance gramActualAllCoreConfigurationFintype (q : ℕ) :
    Fintype (GramActualAllCoreConfiguration q) := Fintype.ofFinite _

 theorem exists_gramAscendingGapArrayInsert_all_core (s r n : ℕ) (hs : 0 < s)
    (hr : r ≤ s) (A : GramMinimalConfiguration (s+n))
    (hA : GramCoreSourcePrefix s r n A) :
    ∃C : GramIndependentGapArray r n,∃B : GramActualAllCoreConfiguration s,
      gramAscendingGapArrayInsert r n hs hr C B.val=A := by
  induction r generalizing n with
  | zero =>
    have hn:=gramCoreSourcePrefix_zero_length A hA
    subst n
    have hFull:=gramCoreSourcePrefix_zero_all_core A hA
    exact ⟨(),⟨A,hFull⟩,rfl⟩
  | succ r ih =>
    obtain ⟨hP,hsuffix⟩:=hA
    have hrl : r < s:=by omega
    let hk : 0 < s+n:=by omega
    let a:=gramCoreSourceOrderEmbedding A hP ⟨r,hrl⟩
    let L:=r+n-a.val+1
    have hgeom:=gramCoreSourcePrefix_head_gap A hP hsuffix hrl
    change 0 < L ∧ a.val+L ≤ s+n ∧
      a∈gramIntrinsicCoreSourcePorts A.1 ∧
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 ∧
      (∀j : ℕ,0 < j → j < L → gramChronologicalEdgeAt hk a j∉gramIntrinsicCoreSourcePorts A.1) ∧
      L-1 ≤ n ∧ a.val+(L-1)=r+n at hgeom
    obtain ⟨hL,hwrap,ha,hend,havoid,ht,hhead⟩:=hgeom
    obtain ⟨q,hq,hlen,i,hi,C,Q,hrec,hS,_hδ,_hcover,_hdirty⟩:=
      exists_gramOriginalMarkedSourceGapInsert A hk a L hL hwrap ha hend havoid
    let t:=L-1
    have hqeq : q=s+(n-t):=by dsimp [t];omega
    let Q':=gramMinimalConfigurationLengthEquiv hqeq Q
    have hS' : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues (Q').1).image
        (gramSourceAfterShift a.val t) := by
      rw [gramMinimalConfigurationLengthEquiv_sourceValues]
      exact hS
    have hPrefix : GramCoreSourcePrefix s r (n-t) Q':=
      gramCoreSourcePrefix_of_gap_erasure A hP hsuffix hrl ht hhead Q' hS'
    obtain ⟨T,B,hT⟩:=ih (n-t) (by omega) Q' hPrefix
    let G : GramIndependentGapArray (r+1) n:=⟨⟨t,by dsimp [t];omega⟩,C,T⟩
    refine ⟨G,B,?_⟩
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (s+(n-t))+t=s+n)
        (gramOrderedGapInsert (by omega) ⟨r+(n-t),by omega⟩ t C
          (gramAscendingGapArrayInsert r (n-t) hs (by omega) T B.val))=A
    rw [hT]
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (s+(n-t))+t=s+n)
        (gramOrderedGapInsert (by omega) ⟨r+(n-t),by omega⟩ t C
          (gramMinimalConfigurationLengthEquiv hqeq Q))=A
    rw [←gramOrderedGapInsert_parent_transport hq (by omega) hqeq i
      (⟨r+(n-t),by omega⟩ : Fin (s+(n-t))) (by change i.val=r+(n-t);dsimp [t];omega) t C Q,
      gramMinimalConfigurationLengthEquiv_trans]
    exact hrec

 theorem exists_gramRootedAllCoreGapArrayDecode (q n : ℕ) (hq : 0 < q)
    (A : GramMinimalConfiguration (q+n)) (hA : GramRootedCoreSourceSlice q A) :
    ∃C : GramIndependentGapArray q n,∃B : GramActualAllCoreConfiguration q,
      gramAscendingGapArrayInsert q n hq le_rfl C B.val=A ∧
      gramDimensionDeficit A.1=gramDimensionDeficit B.val.1 := by
  obtain ⟨C,B,he⟩:=exists_gramAscendingGapArrayInsert_all_core q q n hq le_rfl A
    ((gramCoreSourcePrefix_full q n A).mpr hA)
  refine ⟨C,B,he,?_⟩
  have hd:=congrArg (fun U : GramMinimalConfiguration (q+n)=>gramDimensionDeficit U.1) he
  rw [gramAscendingGapArrayInsert_deficit] at hd
  exact hd.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
