import graph.offdiag.gram.clean.pivot_erasure
import graph.offdiag.gram.dirty.root_segment_domain
import graph.offdiag.gram.core.path_tagged_ports
import graph.offdiag.gram.all.core
import graph.offdiag.gram.short.core

/-!
# Core short terminal

This module collects the following parts, each in its own section:

- `core_contraction`: An actual smaller all-core minimum from a genuine long segment
- `core_short_terminal`: A genuine finite marked all-core geometric terminal
-/

/-! ## `core_contraction` -/

section

/-! # An actual smaller all-core minimum from a genuine long segment

This is geometric contraction existence with actual attachment and tagged
original-port equivalences. The clean branch uses the real cyclic chart;
the dirty branch uses the proved nonloop inverse. No reconstruction oracle,
global history, independent coefficient fiber or sharp count is asserted.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance allCoreContractionQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance allCoreContractionCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramCleanLongStripPivot
variable {n : ℕ} {p : GramWickPattern (n+2)} {C : GramIntrinsicCoreSegmentClass p}
  (P : GramCleanLongStripPivot p C) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)

local notation "L" => P.chart.layout
local notation "q" => P.chart.rotatedPattern
local notation "V" => P.chart.rotatedPairing W
local notation "hm" => P.chart.rotatedPairing_minimal W hmin
local notation "B'" => P.chart.rotatedOther P.B
local notation "N'" => P.chart.rotatedBlock
local notation "hn" => P.chart.rotatedOther_ne P.B P.block_ne
local notation "X'" => P.chart.rotatedSample
local notation "hnb" => P.chart.rotatedNeighbors P.B P.full_neighbors
local notation "hN" => P.chart.edges_eq
local notation "A" => P.chart.boundary
local notation "hr" => P.retained_inactive W hmin
local notation "root" => GramMateEndpointPair.sampleClass
  (GramSafeUnitErasure.retainedPair L q V hm B' N' hn X' hnb hN A)
local notation "boundary" => GramSafeUnitErasure.oldBoundary L q V hm B' N' hn X' hnb hN A hr
local notation "π" => P.chart.permutation W

/-- Actual old-to-original attachment transport at the chosen chart. -/
noncomputable def erasedAttachmentEquiv :
    gramIntrinsicCoreAttachments (P.chart.erasedPattern W) ≃ gramIntrinsicCoreAttachments p := by
  let hf := P.erased_all_core W hmin hfull
  exact (GramSafeUnitErasure.forwardAttachmentEquiv L q V hm B' N' hn X' hnb hN A hr
    (hf (.inr (.inl (P.oldBlock W hmin)))) (hf (.inl root))).trans
      (gramIntrinsicCoreAttachmentCyclicEquiv p P.chart.rotation
        (gramSingletonRotation_next P.chart.retained))

/-- This is the attachment-dependent original endpoint map. Selected
sample and block tags over the same endpoint remain distinct. -/
noncomputable def erasedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (P.chart.erasedPattern W) ≃ GramIntrinsicTaggedCorePort p := by
  let hf := P.erased_all_core W hmin hfull
  exact ((gramCorePathTaggedPortEquiv
    (gramCorePathRestrictedOldEnvelope L q)
    (gramCorePathRestrictedOldEnvelopePairing L q V N' hN)
    (P.oldBlock W hmin) root boundary π
    (hf (.inr (.inl (P.oldBlock W hmin)))) (hf (.inl root))).trans
      (GramSafeUnitErasure.reconstructedTaggedPortEquiv L q V hm B' N' hn X' hnb hN A hr)).trans
        (gramIntrinsicTaggedCorePortCyclicEquiv p W P.chart.rotation
          (gramSingletonRotation_next P.chart.retained))

end GramCleanLongStripPivot

/-- The child is a genuine original minimum. This record intentionally
contains no assumed original-word reconstruction or coefficient fiber. -/
structure GramAllCoreGeometricContraction {k : ℕ} (p : GramWickPattern k) where
  length : ℕ
  configuration : GramMinimalConfiguration length
  positive : 0 < length
  shorter : length < k
  all_core : ∀v : GramIntrinsicDamagedVertex configuration.1,
    GramIntrinsicBridgeCore configuration.1 v
  deficit : gramDimensionDeficit p=gramDimensionDeficit configuration.1
  attachments : gramIntrinsicCoreAttachments configuration.1 ≃ gramIntrinsicCoreAttachments p
  taggedPorts : GramIntrinsicTaggedCorePort configuration.1 ≃ GramIntrinsicTaggedCorePort p

private theorem allCore_long_segment_length_ge_two {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) : 2 ≤ k := by
  have hsub := Nat.card_le_card_of_injective
    (fun e : GramIntrinsicSegmentPhysicalEdge p C => e.val) Subtype.val_injective
  have hE : Nat.card (GramIntrinsicCorePhysicalEdge p)=
      Nat.card (GramIntrinsicDamagedIncidence p) := by
    have hc : Nat.card (GramIntrinsicCorePhysicalEdge p)=
        (gramIntrinsicCoreGraph p).edgeFinset.card := by
      simp only [GramIntrinsicCorePhysicalEdge,SimpleGraph.edgeFinset_card,
        ←Nat.card_eq_fintype_card]
    rw [hc,(gramBareCoreGraphIso p hfull).card_edgeFinset_eq,
      SimpleGraph.edgeFinset_card,←Nat.card_eq_fintype_card]
    exact (Nat.card_congr (gramIntrinsicDamagedIncidenceEdgeEquiv p)).symm
  rw [hE] at hsub
  have hi := gramIntrinsicDamagedIncidence_card_add_loops p W
  have hd := Finset.card_le_card (Finset.subset_univ (gramIntrinsicDirtyOriginalEdges p))
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  omega

/-- Every actual marked long segment has a genuine positive shorter
all-core contraction, with exact deficit and actual enriched port fibers. -/
theorem exists_gramAllCoreGeometricContraction {k : ℕ} (p : GramWickPattern k)
    (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p) (hk : 0 < k)
    (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty)
    (C : GramIntrinsicCoreSegmentClass p)
    (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C)) :
    Nonempty (GramAllCoreGeometricContraction p) := by
  have hk2 := allCore_long_segment_length_ge_two p W hfull C hlong
  obtain ⟨n,rfl⟩ : ∃n,k=n+2 := Nat.exists_eq_add_of_le' hk2
  rcases gramAllCore_long_segment_pivot_data p W hk hfull hA C hlong with hc|hd
  · obtain ⟨P⟩ := hc
    have hpos : 0 < n := by
      obtain ⟨i,hi⟩ := gramIntrinsicCleanBlockEdges_nonempty
        (P.chart.erasedPattern W) (P.oldBlock W hmin)
      have hh := i.isLt
      omega
    exact ⟨{
      length := n
      configuration := ⟨P.chart.erasedPattern W,P.chart.erasedPairing W,rfl⟩
      positive := hpos
      shorter := by omega
      all_core := P.erased_all_core W hmin hfull
      deficit := P.chart.deficit_eq W hmin P.B P.block_ne P.full_neighbors
      attachments := P.erasedAttachmentEquiv W hmin hfull
      taggedPorts := P.erasedTaggedPortEquiv W hmin hfull }⟩
  · obtain ⟨D⟩ := hd
    let hn := D.erased_nonloop W hfull hlong
    let hc := D.outgoing_noncovered W hmin
    exact ⟨{
      length := n+1
      configuration := ⟨gramCyclicSingletonErasedPattern p W D.index D.singleton,
        gramCyclicSingletonErasedPairing p W D.index D.singleton,rfl⟩
      positive := by omega
      shorter := by omega
      all_core := D.erased_all_core W hmin hfull hlong
      deficit := gramCyclicSingletonErasedPattern_deficit p W D.index D.singleton hmin
      attachments := (gramCyclicDirtySingletonErasedAttachmentEquiv p W D.index D.singleton hc hn).trans
        (GramSafePatternEq.attachmentEquiv hmin)
      taggedPorts := (gramCyclicDirtySingletonErasedTaggedPortEquiv p W D.index D.singleton hc hn).trans
        (GramSafePatternEq.taggedPortEquiv hmin) }⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_short_terminal` -/

section

/-! # A genuine finite marked all-core geometric terminal

Strong induction contracts an actual long component at each nonterminal
stage. The resulting proper original minimum has every actual segment
at most four incidences, the same deficit, and constructed attachment and
tagged-port equivalences. This is terminal existence, not a global raw
history decoder or an independent expansion-fiber/count theorem.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramAllCoreShortTerminal {k : ℕ} (p : GramWickPattern k) where
  length : ℕ
  configuration : GramMinimalConfiguration length
  positive : 0 < length
  length_le : length ≤ k
  all_core : ∀v : GramIntrinsicDamagedVertex configuration.1,
    GramIntrinsicBridgeCore configuration.1 v
  marked : (gramIntrinsicCoreAttachments configuration.1).Nonempty
  short_segments : ∀C : GramIntrinsicCoreSegmentClass configuration.1,
    Nat.card (GramIntrinsicSegmentPhysicalEdge configuration.1 C) ≤ 4
  length_bound : length ≤ 56*(gramDimensionDeficit p).toNat
  deficit : gramDimensionDeficit p=gramDimensionDeficit configuration.1
  attachments : gramIntrinsicCoreAttachments configuration.1 ≃ gramIntrinsicCoreAttachments p
  taggedPorts : GramIntrinsicTaggedCorePort configuration.1 ≃ GramIntrinsicTaggedCorePort p

/-- Finite actual length induction, with no supplied complete decoder or
contraction hypothesis. Markedness survives by the constructed A map. -/
theorem exists_gramAllCoreShortTerminal :
    ∀ {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
      (_hmin : gramMinimalPattern W=p) (_hk : 0 < k)
      (_hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
      (_hA : (gramIntrinsicCoreAttachments p).Nonempty),
      Nonempty (GramAllCoreShortTerminal p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p W hmin hk hfull hA
    by_cases hs : ∀C : GramIntrinsicCoreSegmentClass p,
        Nat.card (GramIntrinsicSegmentPhysicalEdge p C) ≤ 4
    · exact ⟨{
        length := k
        configuration := ⟨p,W,hmin⟩
        positive := hk
        length_le := le_rfl
        all_core := hfull
        marked := hA
        short_segments := hs
        length_bound := gramAllCore_short_segments_length_le p W hmin hk hfull hA hs
        deficit := rfl
        attachments := Equiv.refl _
        taggedPorts := Equiv.refl _ }⟩
    · have hlong : ∃C : GramIntrinsicCoreSegmentClass p,
          4 < Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
        by_contra hh
        apply hs
        intro C
        by_contra hc
        exact hh ⟨C,by omega⟩
      obtain ⟨C,hC⟩ := hlong
      obtain ⟨R⟩ := exists_gramAllCoreGeometricContraction p W hmin hk hfull hA C hC
      have hmarked : (gramIntrinsicCoreAttachments R.configuration.1).Nonempty := by
        obtain ⟨a,ha⟩ := hA
        let b := R.attachments.symm ⟨a,ha⟩
        exact ⟨b.val,b.property⟩
      obtain ⟨T⟩ := ih R.length R.shorter R.configuration.1 R.configuration.2.val
        R.configuration.2.property R.positive R.all_core hmarked
      exact ⟨{
        length := T.length
        configuration := T.configuration
        positive := T.positive
        length_le := T.length_le.trans (Nat.le_of_lt R.shorter)
        all_core := T.all_core
        marked := T.marked
        short_segments := T.short_segments
        length_bound := by
          rw [R.deficit]
          exact T.length_bound
        deficit := R.deficit.trans T.deficit
        attachments := T.attachments.trans R.attachments
        taggedPorts := T.taggedPorts.trans R.taggedPorts }⟩

/-- A selected actual terminal, justified by the finite construction
above. No original raw word is hidden in a reconstruction field. -/
noncomputable def gramActualAllCoreShortTerminal {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
    (hk : 0 < k) (hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v)
    (hA : (gramIntrinsicCoreAttachments p).Nonempty) : GramAllCoreShortTerminal p :=
  Classical.choice (exists_gramAllCoreShortTerminal p W hmin hk hfull hA)

end EllipsoidFitting.Graph.CompressedLiftGram

end
