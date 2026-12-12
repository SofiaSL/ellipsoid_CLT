import graph.offdiag.gram.intrinsic.local
import graph.offdiag.gram.source.interval_phase_geometry
import graph.offdiag.gram.intrinsic.attachment_erasure
import graph.offdiag.gram.adjacent_closed_intervals
import graph.offdiag.gram.leading.word_glue
import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.ordered.unit_rebuild

/-!
# Gap corner rebuild

This module collects the following parts, each in its own section:

- `aligned_attachment`: A complete far excursion starting at its actual outgoing edge
- `corner_first_excursion`: The first complete leading excursion inside an actual source corner
- `corner_leading`: An actual maximal source corner is one genuine leading word
- `gap_corner_rebuild`: The actual corner-only gap is exactly the ordered M construction
-/

/-! ## `aligned_attachment` -/

section

/-! # A complete far excursion starting at its actual outgoing edge

When the outgoing original block is offcore and its source sample is core,
the whole far component begins at chronological position zero. The closed
local word therefore has the literal supplied start, rather than merely a
start in the same sample class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramSourceAlignedAttachment_source_adj {k : ℕ} (p : GramWickPattern k)
    (a : Fin k) : (gramIntrinsicDamagedGraph p).Adj (.inl (Quotient.mk p.sample a))
      (.inr (gramIntrinsicDamagedBlockOfEdge p a)) :=
  (mem_gramActiveSamples p _ _).mpr
    (gramSampleDegree_source_pos p _ a (gramIntrinsicDamagedBlockOfEdge_mem p a))

/-- The actual first outgoing far edge forces the initial cut to be zero. -/
theorem exists_gramSourceAlignedAttachment_length {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a))) :
    ∃ n : ℕ,∃ _hn0 : 0< n,∃ hn : n≤ k,
      gramLocalCyclicEdges hk a hn=
        gramIntrinsicFarEdges p (.inl (Quotient.mk p.sample a))
          (.inr (gramIntrinsicDamagedBlockOfEdge p a)) ∧
      p.sample.r (gramChronologicalEdgeAt hk a n) a := by
  classical
  obtain ⟨α,β,hαβ,hβk,_,hβ,hrange⟩ :=
    exists_gramIntrinsicSampleAttachmentWholeEdgeInterval p W hk a
      (.inr (gramIntrinsicDamagedBlockOfEdge p a))
      (gramSourceAlignedAttachment_source_adj p a) hx hy
  have hfar : GramIntrinsicFarComponent p (.inl (Quotient.mk p.sample a))
      (.inr (gramIntrinsicDamagedBlockOfEdge p a))
      (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a 0))) := by
    rw [gramChronologicalEdgeAt_zero]
    exact SimpleGraph.Reachable.refl _
  have hzero := (hrange ⟨0,hk⟩).mp hfar
  change α≤0 ∧ 0<β at hzero
  have hα : α=0 := by omega
  subst α
  refine ⟨β,by omega,hβk,?_,hβ⟩
  apply Finset.ext
  intro e
  obtain ⟨t,ht⟩ := (gramChronologicalIndexEquiv hk a).surjective e
  have ht' : gramChronologicalEdgeAt hk a t.val=e := ht
  rw [mem_gramIntrinsicFarEdges_iff_blockOfEdge p W]
  have hr := hrange t
  rw [ht'] at hr
  rw [hr]
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hi0 : gramChronologicalEdgeAt hk a i.val=e := hi
    have hi' : gramChronologicalEdgeAt hk a i.val=
        gramChronologicalEdgeAt hk a t.val := hi0.trans ht'.symm
    have hit : i.val< k := by have := i.isLt;omega
    have heq : (⟨i.val,hit⟩ : Fin k)=t :=
      gramChronologicalEdgeAt_injective hk a hi'
    have hv : i.val=t.val := congrArg (fun q : Fin k => q.val) heq
    exact ⟨Nat.zero_le _,by have := i.isLt;omega⟩
  · intro he
    apply Finset.mem_image.mpr
    refine ⟨⟨t.val,he.2⟩,Finset.mem_univ _,?_⟩
    exact ht'

/-- An actual complete far interval with its start fixed to the literal
outgoing original edge. No extra local mate or minimum hypothesis occurs. -/
theorem exists_gramSourceAlignedAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a))) :
    ∃ I : GramIntrinsicSampleAttachmentClosedInterval p hk a
        (.inr (gramIntrinsicDamagedBlockOfEdge p a)),I.start=a := by
  obtain ⟨n,hn0,hn,hedges,hclose⟩ :=
    exists_gramSourceAlignedAttachment_length p W hk a hx hy
  exact ⟨⟨n,hn0,hn,a,hedges,p.sample.refl a,hclose⟩,rfl⟩

noncomputable def gramSourceAlignedAttachmentClosedInterval {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a))) :
    GramIntrinsicSampleAttachmentClosedInterval p hk a
      (.inr (gramIntrinsicDamagedBlockOfEdge p a)) :=
  Classical.choose (exists_gramSourceAlignedAttachmentClosedInterval p W hk a hx hy)

@[simp] theorem gramSourceAlignedAttachmentClosedInterval_start {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a))) :
    (gramSourceAlignedAttachmentClosedInterval p W hk a hx hy).start=a :=
  Classical.choose_spec (exists_gramSourceAlignedAttachmentClosedInterval p W hk a hx hy)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `corner_first_excursion` -/

section

/-! # The first complete leading excursion inside an actual source corner

A complete far interval starting on an offcore block stops before the next
retained source. At the actual B/S phase cut this supplies a positive local
leading word contained in the remaining corner. Empty corners require no
excursion. No local closure, zero deficit, or reconstruction is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem GramIntrinsicSampleAttachmentClosedInterval.length_le_until_source {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k) (a : Fin k)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample a)))
    (hy : ¬GramIntrinsicBridgeCore p (.inr (gramIntrinsicDamagedBlockOfEdge p a)))
    (I : GramIntrinsicSampleAttachmentClosedInterval p hk a
      (.inr (gramIntrinsicDamagedBlockOfEdge p a))) (hstart : I.start=a)
    (L : ℕ) (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p) :
    I.length≤ L := by
  by_contra hn
  have hL : L< I.length := by omega
  have hmem : gramChronologicalEdgeAt hk a L∈gramLocalCyclicEdges hk I.start I.bound := by
    apply Finset.mem_image.mpr
    refine ⟨⟨L,hL⟩,Finset.mem_univ _,?_⟩
    change gramChronologicalEdgeAt hk I.start L=gramChronologicalEdgeAt hk a L
    rw [hstart]
  have hfar := (mem_gramIntrinsicFarEdges_iff_blockOfEdge p W _ _ _).mp
    (I.edges_eq ▸ hmem)
  exact gramIntrinsicFar_not_core p hk _ _
    (gramSourceAlignedAttachment_source_adj p a) hx hy _ hfar
    ((mem_gramIntrinsicCoreSourcePorts p _).mp hend).2

/-- At any actual core-sample return inside the S phase, the next full far
excursion is a genuine leading local word and fits in the remaining suffix. -/
theorem exists_gramSourceCornerFirstExcursion_at {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (hβt : β≤ t) (htL : t< L)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))) :
    let b := gramChronologicalEdgeAt hk a t
    ∃ I : GramIntrinsicSampleAttachmentClosedInterval p hk b
        (.inr (gramIntrinsicDamagedBlockOfEdge p b)),
      I.start=b ∧ I.length≤ L-t ∧
      gramDimensionDeficit (gramLocalClosedPattern p hk I.start I.bound)=0 ∧
      gramMinimalPattern (I.pairing p W hk b (.inr (gramIntrinsicDamagedBlockOfEdge p b))
        (gramSourceAlignedAttachment_source_adj p b) hx
        (gramSourceIntervalCorePhaseCut_suffix_block_offcore p hk v0 a L β havoid hcut t hβt htL))=
          gramLocalClosedPattern p hk I.start I.bound := by
  let b := gramChronologicalEdgeAt hk a t
  have hy := gramSourceIntervalCorePhaseCut_suffix_block_offcore p hk v0 a L β havoid hcut t hβt htL
  let I := gramSourceAlignedAttachmentClosedInterval p W hk b hx hy
  have hstart : I.start=b := gramSourceAlignedAttachmentClosedInterval_start p W hk b hx hy
  have he : gramChronologicalEdgeAt hk b (L-t)=gramChronologicalEdgeAt hk a L := by
    dsimp only [b]
    rw [gramChronologicalEdgeAt_add,Nat.add_sub_of_le (Nat.le_of_lt htL)]
  have hbound : I.length≤ L-t :=
    I.length_le_until_source p W hk b hx hy hstart (L-t) (he.symm ▸ hend)
  exact ⟨I,hstart,hbound,
    gramIntrinsicSampleAttachmentClosedInterval_zero_deficit p W hk b
      (.inr (gramIntrinsicDamagedBlockOfEdge p b))
      (gramSourceAlignedAttachment_source_adj p b) hx hy I,
    gramIntrinsicSampleAttachmentClosedInterval_minimal p W hk b
      (.inr (gramIntrinsicDamagedBlockOfEdge p b))
      (gramSourceAlignedAttachment_source_adj p b) hx hy I⟩

/-- In particular the literal phase switch begins such an excursion
whenever the corner has positive length. -/
theorem exists_gramSourceCornerFirstExcursion {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (hβL : β< L) :
    ∃ I : GramIntrinsicSampleAttachmentClosedInterval p hk
        (gramChronologicalEdgeAt hk a β)
        (.inr (gramIntrinsicDamagedBlockOfEdge p (gramChronologicalEdgeAt hk a β))),
      I.start=gramChronologicalEdgeAt hk a β ∧ I.length≤ L-β ∧
      gramDimensionDeficit (gramLocalClosedPattern p hk I.start I.bound)=0 := by
  have hx := (gramSourceIntervalCorePhaseCut_switch p hk v0 a L β havoid hcut).2.1
  obtain ⟨I,hs,hl,hδ,_⟩ := exists_gramSourceCornerFirstExcursion_at p W hk v0 a L β
    havoid hcut hend β le_rfl hβL hx
  exact ⟨I,hs,hl,hδ⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `corner_leading` -/

section

/-! # An actual maximal source corner is one genuine leading word

The proof follows the original suffix in order. Its first outgoing far
block supplies a whole positive leading excursion, which closes at the
same core sample and stops before the next retained source. Strong
induction concatenates exactly those original restrictions. Empty corners
remain M0; no local closure or zero-deficit conclusion is supplied as an
assumption.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A statement about the actual restriction of an original interval,
with M0 separated from the genuine positive generated leading family. -/
def GramOriginalLeadingIntervalRestriction {k : ℕ} (hk : 0< k) (b : Fin k)
    (N : ℕ) (P : GramRawPairing k) : Prop :=
  ∃ hN : N≤ k,∃ hc : GramLocalIntervalMateClosed hk b hN P,
    N=0 ∨ ∃ C : GramZeroDefectSlice N,
      gramMinimalConfigurationRaw C.val=gramLocalClosedRawPairing hk b hN P hc

/-- Every actual core-sample return in the sample phase begins a complete
leading suffix. All pieces are restricted from the same original mate. -/
theorem gramSourceCorner_leadingRestriction_at {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ) (hLk : L≤ k)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p)
    (t : ℕ) (hβt : β≤ t) (htL : t≤ L)
    (hx : GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t)))) :
    GramOriginalLeadingIntervalRestriction hk (gramChronologicalEdgeAt hk a t) (L-t) W.val := by
  have go (N : ℕ) : ∀ t : ℕ,t+N=L → β≤ t →
      GramIntrinsicBridgeCore p (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a t))) →
      GramOriginalLeadingIntervalRestriction hk (gramChronologicalEdgeAt hk a t) N W.val := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u hu hβu hxu
      have hNk : N≤ k := by omega
      by_cases hz : N=0
      · subst N
        exact ⟨Nat.zero_le k,gramLocalIntervalMateClosed_zero hk _ W.val,Or.inl rfl⟩
      have hN0 : 0< N := Nat.pos_of_ne_zero hz
      have huL : u< L := by omega
      let b := gramChronologicalEdgeAt hk a u
      have hy := gramSourceIntervalCorePhaseCut_suffix_block_offcore p hk v0 a L β
        havoid hcut u hβu huL
      obtain ⟨I,hstart,hlen,hδ,hminimum⟩ := exists_gramSourceCornerFirstExcursion_at p W hk v0 a L β
        havoid hcut hend u hβu huL hxu
      have hn : I.length≤ N := by omega
      have hfirst : GramLocalIntervalMateClosed hk b I.bound W.val := by
        have h := I.mate_closed p W hk b (.inr (gramIntrinsicDamagedBlockOfEdge p b))
          (gramSourceAlignedAttachment_source_adj p b) hxu hy
        simpa only [hstart] using h
      let Pfirst : GramZeroDefectSlice I.length :=
        ⟨⟨gramLocalClosedPattern p hk I.start I.bound,
          I.pairing p W hk b (.inr (gramIntrinsicDamagedBlockOfEdge p b))
            (gramSourceAlignedAttachment_source_adj p b) hxu hy,hminimum⟩,hδ⟩
      have hrawfirst : gramMinimalConfigurationRaw Pfirst.val=
          gramLocalClosedRawPairing hk b I.bound W.val hfirst := by
        change gramLocalClosedRawPairing hk I.start I.bound W.val _=_
        exact gramLocalClosedRawPairing_start_congr hk I.start b I.bound W.val _ hfirst hstart
      rcases lt_or_eq_of_le hn with hnlt|hne
      · have hq0 : 0< N-I.length := by omega
        have hqN : N-I.length< N := by have := I.positive;omega
        have huq : (u+I.length)+(N-I.length)=L := by omega
        have hclose : p.sample.r (gramChronologicalEdgeAt hk a (u+I.length)) b := by
          have h := I.closes
          rw [hstart,gramChronologicalEdgeAt_add] at h
          exact h
        have hxnext : GramIntrinsicBridgeCore p
            (.inl (Quotient.mk p.sample (gramChronologicalEdgeAt hk a (u+I.length)))) := by
          rw [Quotient.sound hclose]
          exact hxu
        obtain ⟨hq,hct,hor⟩ := ih (N-I.length) hqN (u+I.length) huq (by omega) hxnext
        obtain ⟨Q,hrawQ⟩ := hor.resolve_left (Nat.ne_of_gt hq0)
        have hchart : gramChronologicalEdgeAt hk b I.length=
            gramChronologicalEdgeAt hk a (u+I.length) := by
          dsimp only [b]
          rw [gramChronologicalEdgeAt_add]
        have htail : GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk b I.length)
            ((Nat.sub_le N I.length).trans hNk) W.val := by
          rw [hchart]
          exact hct
        have hrawtail : gramMinimalConfigurationRaw Q.val=
            gramLocalClosedRawPairing hk (gramChronologicalEdgeAt hk b I.length)
              ((Nat.sub_le N I.length).trans hNk) W.val htail :=
          hrawQ.trans (gramLocalClosedRawPairing_start_congr hk _ _ hq W.val hct _ hchart.symm)
        have hfull : GramLocalIntervalMateClosed hk b hNk W.val :=
          gramLocalIntervalMateClosed_append hk b hNk hn W.val hfirst htail
        let C : GramZeroDefectSlice N := gramLeadingWordGlue hN0 ⟨0,hN0⟩ hn I.positive hq0 Pfirst Q
        refine ⟨hNk,hfull,Or.inr ⟨C,?_⟩⟩
        change gramMinimalConfigurationRaw
          (gramLeadingWordGlue hN0 ⟨0,hN0⟩ hn I.positive hq0 Pfirst Q).val=_
        rw [gramLeadingWordGlue_raw,hrawfirst,hrawtail]
        exact gramLocalClosedRawPairing_append hk b hN0 hNk hn hnlt W.val hfull hfirst htail
      · subst N
        exact ⟨I.bound,hfirst,Or.inr ⟨Pfirst,hrawfirst⟩⟩
  exact go (L-t) t (by omega) hβt hx

/-- The true phase switch starts the maximal corner, including its M0 case. -/
theorem gramSourceCorner_leadingRestriction {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hk : 0< k)
    (v0 : GramIntrinsicCoreVertex p) (a : Fin k) (L β : ℕ) (hLk : L≤ k)
    (havoid : ∀t : ℕ,0< t → t< L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts p)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState p hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge p a)
      (Quotient.mk p.sample (gramChronologicalEdgeAt hk a L)) β)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts p) :
    GramOriginalLeadingIntervalRestriction hk (gramChronologicalEdgeAt hk a β) (L-β) W.val :=
  gramSourceCorner_leadingRestriction_at p W hk v0 a L β hLk havoid hcut hend β le_rfl hcut.2.1
    (gramSourceIntervalCorePhaseCut_switch p hk v0 a L β havoid hcut).2.1

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_corner_rebuild` -/

section

/-! # The actual corner-only gap is exactly the ordered M construction

When the true phase switches at its first positive sample, the complete
remaining gap is the actual leading restriction. Its literal chart is
before the next retained old edge, including the final cyclic gap. The
proper old generated minimum is obtained by the checked actual erasure.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem gramOrderedTreeInsert_of_positive {q n : ℕ}
    (hq : 0 < q) (hn : 0 < n) (i : Fin q) (P : GramZeroDefectSlice n)
    (Q : GramMinimalConfiguration q) :
    gramOrderedTreeInsert hq i n (gramRootedLeadingWordOfSlice hn P) Q=
      gramOrderedLeadingExtend hq hn i P Q := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- The same literal corner chart works before an ordinary successor and
before the cyclic root. It is determined only by actual original values. -/
theorem gramSourceGapCorner_orderedStart {k : ℕ} (hk : 0 < k) (a : Fin k)
    (L : ℕ) (hL : 1 < L) (hwrap : a.val+L ≤ k)
    (i : Fin (k-(L-1))) (hi : i.val=a.val) :
    gramOrderedLeadingStart hk (by omega : L-1 ≤ k) (by omega : 0 < L-1)
      (by have := a.isLt;omega : 0 < k-(L-1)) (nextIndex i)=
        gramChronologicalEdgeAt hk a 1 := by
  apply Fin.ext
  change (if (nextIndex i).val=0 then k-(L-1) else (nextIndex i).val)=
    (a.val+1)%k
  have hnext : (nextIndex i).val=if a.val+1 < k-(L-1) then a.val+1 else 0 := by
    change (i.val+1)%(k-(L-1))=_
    rw [hi]
    by_cases ht : a.val+1 < k-(L-1)
    · rw [Nat.mod_eq_of_lt ht,ite_eq_left ht]
    · have he : a.val+1=k-(L-1) := by have := i.isLt;omega
      rw [he,Nat.mod_self]
      simp only [lt_self_iff_false,ite_false]
  rw [hnext,Nat.mod_eq_of_lt (by omega : a.val+1 < k)]
  by_cases ht : a.val+1 < k-(L-1)
  · rw [ite_eq_left ht,ite_eq_right (by omega : ¬a.val+1=0)]
  · rw [ite_eq_right ht,ite_eq_left rfl]
    have := i.isLt
    omega

/-- Actual geometry supplies a genuine M record and a genuine exterior,
whose canonical rooted insertion reconstructs the original minimum.
There is no exterior-minimality or reconstruction premise. -/
theorem exists_gramSourceGapCorner_rebuild {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k)
    (v0 : GramIntrinsicCoreVertex A.1) (a : Fin k) (L : ℕ)
    (hwrap : a.val+L ≤ k)
    (havoid : ∀t : ℕ,0 < t → t < L →
      gramChronologicalEdgeAt hk a t∉gramIntrinsicCoreSourcePorts A.1)
    (hcut : GramBlockSamplePhaseCut (gramSourceIntervalCoreState A.1 hk v0 a) L
      (gramIntrinsicDamagedBlockOfEdge A.1 a)
      (Quotient.mk A.1.sample (gramChronologicalEdgeAt hk a L)) 1)
    (hend : gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1) :
    ∃ hq : 0 < k-(L-1),∃ i : Fin (k-(L-1)),i.val=a.val ∧
      ∃ P : GramRootedLeadingWord (L-1),∃ Q : GramMinimalConfiguration (k-(L-1)),
        gramMinimalConfigurationLengthEquiv (by have := a.isLt;have := hcut.2.1;omega :
          (k-(L-1))+(L-1)=k)
          (gramOrderedTreeInsert hq (nextIndex i) (L-1) P Q)=A := by
  have hL : 1 ≤ L := hcut.2.1
  by_cases hz : L-1=0
  · have hL1 : L=1 := by omega
    subst L
    exact ⟨hk,a,rfl,(),A,rfl⟩
  have hn0 : 0 < L-1 := by omega
  have hn : L-1 ≤ k := by have := a.isLt;omega
  have hq : 0 < k-(L-1) := by have := a.isLt;omega
  let i : Fin (k-(L-1)) := ⟨a.val,by omega⟩
  let j := nextIndex i
  have hstart : gramOrderedLeadingStart hk hn hn0 hq j=
      gramChronologicalEdgeAt hk a 1 :=
    gramSourceGapCorner_orderedStart hk a L (by omega) hwrap i rfl
  obtain ⟨hN,hclosed,hor⟩ := gramSourceCorner_leadingRestriction A.1 A.2.val hk v0 a L 1
    (by omega : L ≤ k) havoid hcut hend
  obtain ⟨P,hP⟩ := hor.resolve_left hz
  change GramLocalIntervalMateClosed hk (gramChronologicalEdgeAt hk a 1) hN
    (gramMinimalConfigurationRaw A) at hclosed
  have hclose : A.1.sample.r
      (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk hn hn0 hq j) (L-1))
      (gramOrderedLeadingStart hk hn hn0 hq j) := by
    rw [hstart,gramChronologicalEdgeAt_add]
    have he : 1+(L-1)=L := by omega
    rw [he]
    exact A.1.sample.symm
      (gramSourceIntervalCorePhaseCut_switch A.1 hk v0 a L 1 havoid hcut).2.2.2
  have hc : GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk hn hn0 hq j)
      hn (gramMinimalConfigurationRaw A) := by
    rw [hstart]
    exact hclosed
  let Q := gramOrderedLeadingErase hk hn hn0 hq j A hclose hc
  have hP' : gramMinimalConfigurationRaw P.val=
      (gramOrderedLeadingEraseRaw hk hn hn0 hq j (gramMinimalConfigurationRaw A) hc).1 := by
    change gramMinimalConfigurationRaw P.val=
      gramLocalClosedRawPairing hk (gramOrderedLeadingStart hk hn hn0 hq j)
        hn (gramMinimalConfigurationRaw A) hc
    exact hP.trans (gramLocalClosedRawPairing_start_congr hk
      (gramChronologicalEdgeAt hk a 1) (gramOrderedLeadingStart hk hn hn0 hq j)
      hN (gramMinimalConfigurationRaw A) hclosed _ hstart.symm)
  have hrec : gramOrderedLeadingInsert hk hn hn0 hq j P Q=A :=
    gramOrderedLeadingErase_rebuild hk hn hn0 hq j A hclose hc P hP'
  refine ⟨hq,i,rfl,gramRootedLeadingWordOfSlice hn0 P,Q,?_⟩
  rw [gramOrderedTreeInsert_of_positive]
  exact (gramOrderedLeadingExtend_transport hk hn hn0 hq rfl j j rfl P Q).trans hrec

end EllipsoidFitting.Graph.CompressedLiftGram

end
