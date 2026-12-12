import graph.offdiag.gram.core.path_graph_iso
import graph.offdiag.gram.restricted.opposite_pair
import graph.offdiag.gram.clean.reader_pivot_identification
import graph.offdiag.gram.clean.two_edge_permutation_independent

/-!
# Last reader unit identification

This module collects the following parts, each in its own section:

- `insert_restriction`: Actual restriction of an independently inserted clean unit
- `last_reader_restriction`: Literal lower-word recovery in the computed clean root chart
- `last_reader_unit_identification`: Actual unit identification after computed last-root normalization
-/

/-! ## `insert_restriction` -/

section

/-! # Actual restriction of an independently inserted clean unit

The new intrinsic unit and its true original support identify the actual
restricted old raw word. Every old mate is recovered literally. Thus both
generated old kernels are the original old minimum, not a supplied inverse
kernel or an old-clean assumption.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.FiniteDoubleGap

/-- The actual two sorted erased edges determine their literal gap
layout uniquely. No chosen layout address survives the inverse. -/
theorem layout_eq_of_edge_pair_eq {k : ℕ} (L K : Layout k)
    (h : ({left L,right L} : Finset _) = {left K,right K}) : L = K := by
  have hp : ({left L,right L} : Set (Fin (k+2))) = {left K,right K} := by
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      congrArg (fun F : Finset (Fin (k+2)) => (F : Set (Fin (k+2)))) h
  have hlt (M : Layout k) : left M < right M := by
    change M.leftGap.val < M.rightGap.val+1
    exact Nat.lt_succ_of_le M.ordered
  rcases Set.pair_eq_pair_iff.mp hp with ⟨hl,hr⟩|⟨hl,hr⟩
  · have hl' : L.leftGap = K.leftGap := Fin.ext (congrArg (fun i : Fin (k+2) => i.val) hl)
    have hr' : L.rightGap = K.rightGap := by
      apply Fin.ext
      have hv := congrArg (fun i : Fin (k+2) => i.val) hr
      change L.rightGap.val+1 = K.rightGap.val+1 at hv
      omega
    cases L
    cases K
    cases hl'
    cases hr'
    rfl
  · have hK := hlt K
    rw [←hr,←hl] at hK
    exact False.elim (lt_asymm (hlt L) hK)

end EllipsoidFitting.Graph.FiniteDoubleGap

namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanRestrictionQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

section
variable {k : ℕ} (p : GramWickPattern k) (W : GramPatternPairing p)
  (B : GramIntrinsicCleanBlocks (gramMinimalPattern W))
  (S : Quotient (gramMinimalPattern W).sample)
  (A : GramCorePathBoundary (gramMinimalPattern W) B S) (π : Equiv.Perm (Fin 2))

local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "hN" => gramCorePathNewBlock_edges p W B S A π

/-- This is the actual intrinsic-unit restriction operation, not merely
injectivity of a constructor at a fixed supplied old word. -/
theorem gramCorePathInserted_restrict_raw :
    gramCorePathRestrictedOldRaw A.layout Q U N hN = W.val := by
  apply Wick.Pairing.ext
  intro x
  apply (gramCorePathOldSlot A.layout).injective
  exact (gramCorePathRestrictedOldRaw_mates A.layout Q U N hN x).symm.trans
    (gramCorePathInsert_old A.layout A.side π W.val x)

/-- Actual generated sample and coordinate kernels of the restricted
word recover the old generated minimum exactly. -/
theorem gramCorePathInserted_restrict_pattern :
    gramCorePathRestrictedOldPattern A.layout Q U N hN = gramMinimalPattern W := by
  apply GramWickPattern.ext
  · change gramSampleSetoid (gramCorePathRestrictedOldRaw A.layout Q U N hN) =
      gramSampleSetoid W.val
    rw [gramCorePathInserted_restrict_raw]
  · change gramCoordinateSetoid (gramCorePathRestrictedOldRaw A.layout Q U N hN) =
      gramCoordinateSetoid W.val
    rw [gramCorePathInserted_restrict_raw]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_restriction` -/

section

/-! # Literal lower-word recovery in the computed clean root chart

The original counterpart fixes the output rotation. Actual cyclic support
membership identifies the two erased edges, so their sorted layout is the
computed insertion layout. The old-slot mate equations then recover every
lower raw mate, without a supplied lower generated-kernel equality.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance readerRestrictionQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance readerRestrictionCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "zn" => gramCorePathTaggedPortEquiv p W B S A π
  (hfull (Sum.inr (Sum.inl B))) (hfull (Sum.inl S)) z
local notation "r" => gramSingletonRotation (gramIntrinsicTaggedCorePort_original zn).1
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π
local notation "Nu" => gramCanonicalCleanLastReaderUnit p W z hfull hc π
local notation "Su" => (Q).cyclicSampleEquiv r

private noncomputable def cleanReaderChartFreshSample :
    Quotient (gramCanonicalCleanLastReader p W z hfull hc π).1.1.sample :=
  (Su).symm (gramCorePathNewSampleClass p W B S A π)

private abbrev CleanReaderChart :=
  GramCyclicUnitChart (gramCanonicalCleanLastReader p W z hfull hc π).1.1
    (gramCanonicalCleanLastReaderUnit p W z hfull hc π)
    (cleanReaderChartFreshSample p W z hfull hc π)

variable (R : CleanReaderChart p W z hfull hc π)
  (hretained : R.retained=
    (GramSafeUnitErasure.originalRootCounterpart
      (gramCanonicalCleanLastReader p W z hfull hc π).1.1
      (gramCanonicalCleanLastReaderUnit p W z hfull hc π)
      (gramCanonicalCleanLastReader p W z hfull hc π).2.val).1)
  (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
include hretained hzlast

/-- This is derived from the genuine literal root, not a cyclic chart
alignment assumption on the independent record. -/
theorem gramCanonicalCleanLastReader_chart_rotation : R.rotation=(r).symm :=
  (congrArg gramSingletonRotation hretained).trans
    (gramCanonicalCleanLastReader_counterpart_rotation p W z hfull hc π hzlast)

/-- The true unit's erased pair fixes the chronological layout uniquely. -/
theorem gramCanonicalCleanLastReader_chart_layout : R.layout=(A).layout := by
  have hrot:=gramCanonicalCleanLastReader_chart_rotation p W z hfull hc π R hretained hzlast
  have hedges : gramIntrinsicCleanBlockEdges R.rotatedPattern R.rotatedBlock=
      ({FiniteDoubleGap.left (A).layout,FiniteDoubleGap.right (A).layout} : Finset _) := by
    ext i
    have h1:=gramIntrinsicCleanBlock_cyclicPullback_edge_mem (X).1.1 R.rotation
      (gramSingletonRotation_next R.retained) Nu i
    have h2:=gramIntrinsicCleanBlock_cyclicPullback_edge_mem Q r
      (gramSingletonRotation_next (gramIntrinsicTaggedCorePort_original zn).1) N (R.rotation i)
    change (i∈gramIntrinsicCleanBlockEdges R.rotatedPattern R.rotatedBlock) ↔
      (R.rotation i∈gramIntrinsicCleanBlockEdges (X).1.1 Nu) at h1
    change (R.rotation i∈gramIntrinsicCleanBlockEdges (X).1.1 Nu) ↔
      (r (R.rotation i)∈gramIntrinsicCleanBlockEdges Q N) at h2
    have hh:=h1.trans h2
    rw [hrot,Equiv.apply_symm_apply,gramCorePathNewBlock_edges] at hh
    exact hh
  exact FiniteDoubleGap.layout_eq_of_edge_pair_eq R.layout (A).layout
    (R.edges_eq.symm.trans hedges)

/-- Actual original lower raw mates are recovered by the genuine chart's
restriction operation; no lower pattern or old-clean premise is supplied. -/
theorem gramCanonicalCleanLastReader_chart_restrict_raw :
    (R.erasedPairing (X).1.2.val).val=W.val := by
  have hL:=gramCanonicalCleanLastReader_chart_layout p W z hfull hc π R hretained hzlast
  have hrot:=gramCanonicalCleanLastReader_chart_rotation p W z hfull hc π R hretained hzlast
  have hraw : (R.rotatedPairing (X).1.2.val).val=gramCanonicalCleanPortInsert p W a π := by
    change gramRawPairingReindex (X).1.2.val.val R.rotation=_
    rw [hrot]
    exact gramRawPairingReindex_symm (gramCanonicalCleanPortInsert p W a π) r
  have he (t : GramWickSlot (n+1)) : gramCorePathOldSlot R.layout t=gramCorePathOldSlot (A).layout t :=
    congrArg (fun L : FiniteDoubleGap.Layout (n+1)=>gramCorePathOldSlot L t) hL
  apply Wick.Pairing.ext
  intro x
  apply (gramCorePathOldSlot (A).layout).injective
  have hm:=gramCorePathRestrictedOldRaw_mates R.layout R.rotatedPattern
    (R.rotatedPairing (X).1.2.val) R.rotatedBlock R.edges_eq x
  change (R.rotatedPairing (X).1.2.val).val.val (gramCorePathOldSlot R.layout x)=
    gramCorePathOldSlot R.layout ((R.erasedPairing (X).1.2.val).val.val x) at hm
  calc
    _=gramCorePathOldSlot R.layout ((R.erasedPairing (X).1.2.val).val.val x) := (he _).symm
    _=(R.rotatedPairing (X).1.2.val).val.val (gramCorePathOldSlot R.layout x) := hm.symm
    _=(gramCanonicalCleanPortInsert p W a π).val (gramCorePathOldSlot (A).layout x) :=
      (congrArg (fun V : GramRawPairing ((n+1)+2)=>V.val (gramCorePathOldSlot R.layout x)) hraw).trans
        (congrArg (gramCanonicalCleanPortInsert p W a π).val (he x))
    _=gramCorePathOldSlot (A).layout (W.val.val x) :=
      gramCorePathInsert_old (A).layout (A).side π W.val x

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_unit_identification` -/

section

/-! # Actual unit identification after computed last-root normalization

The boundary facts extracted from a genuine normalized pivot transport
back through the literal cyclic equivalence. Unrotated insertion geometry
then identifies the actual inserted unit and fresh sample. No output unit
or root-alignment equality is supplied as a premise.
-/

open scoped Classical
set_option quotPrecheck false
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance cleanUnitIdentificationQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cleanUnitIdentificationCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
    GramIntrinsicBridgeCore (gramMinimalPattern W) v)
  (hc : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicCoveredEdges (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
local notation "a" => (Subtype.mk (gramIntrinsicTaggedCorePort_original z) hc :
  GramCleanIncidencePort (gramMinimalPattern W))
local notation "B" => gramCleanIncidencePortBlock (gramMinimalPattern W) a
local notation "S" => gramSampleEndpointClass (gramMinimalPattern W) (a).val
local notation "A" => gramCleanIncidencePortBoundary (gramMinimalPattern W) a
local notation "Q" => gramCorePathInsertedPattern p W B S A π
local notation "U" => gramCorePathInsertedPairing p W B S A π
local notation "N" => gramCorePathNewBlock p W B S A π
local notation "fresh" => gramCorePathNewSampleClass p W B S A π
local notation "hBc" => hfull (Sum.inr (Sum.inl B))
local notation "hSc" => hfull (Sum.inl S)
local notation "zn" => gramCorePathTaggedPortEquiv p W B S A π hBc hSc z
local notation "i" => (gramIntrinsicTaggedCorePort_original zn).1
local notation "r" => gramSingletonRotation i
local notation "X" => gramCanonicalCleanLastReader p W z hfull hc π
local notation "Eb" => gramIntrinsicCleanBlockCyclicEquiv Q r (gramSingletonRotation_next i)
local notation "Es" => (Q).cyclicSampleEquiv r

noncomputable def gramCanonicalCleanLastReaderFreshSample : Quotient (X).1.1.sample :=
  (Es).symm fresh

/-- Apply this to `P.boundaryData` for the actual boundary pivot chosen
at the normalized output root. Its unit and fresh sample are forced. -/
theorem gramCanonicalCleanLastReader_unit_identification
    (D : GramCleanPivotBoundaryData (X).1.1 (X).2.val) :
    D.unitBlock=gramCanonicalCleanLastReaderUnit p W z hfull hc π ∧
      D.freshSample=gramCanonicalCleanLastReaderFreshSample p W z hfull hc π := by
  let E:=gramIntrinsicTaggedCorePortCyclicEquiv Q U r (gramSingletonRotation_next i)
  let D1:=D.cyclicMap Q U r (gramSingletonRotation_next i)
  have he : E (X).2.val=zn:=E.apply_symm_apply zn
  have hboundary:=D1.boundary
  change
    ((gramIntrinsicTaggedCorePort_attachment (E (X).2.val)).val=Sum.inl D1.leftSample ∧
      (gramIntrinsicTaggedCorePort_original (E (X).2.val)).1∈gramIntrinsicCleanBlockEdges Q D1.unitBlock ∧
      gramSampleEndpointClass Q (gramIntrinsicTaggedCorePort_original (E (X).2.val))=D1.leftSample) ∨
    ((gramIntrinsicTaggedCorePort_attachment (E (X).2.val)).val=Sum.inr (Sum.inl D1.retainedBlock) ∧
      (gramIntrinsicTaggedCorePort_original (E (X).2.val)).1∈gramIntrinsicCleanBlockEdges Q D1.retainedBlock ∧
      gramSampleEndpointClass Q (gramIntrinsicTaggedCorePort_original (E (X).2.val))=D1.freshSample)
      at hboundary
  have ha : (gramIntrinsicTaggedCorePort_attachment (E (X).2.val)).val=
      gramCorePathDamagedVertexMap p W B S A π
        (gramIntrinsicTaggedCorePort_attachment z).val :=
    (congrArg (fun t => (gramIntrinsicTaggedCorePort_attachment t).val) he).trans rfl
  have ho : gramIntrinsicTaggedCorePort_original (E (X).2.val)=
      gramCorePathPortImage p W B S A π
        (gramIntrinsicTaggedCorePort_attachment z).val
        (gramIntrinsicTaggedCorePort_original z) :=
    (congrArg gramIntrinsicTaggedCorePort_original he).trans rfl
  have hb :
      (gramCorePathDamagedVertexMap p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val=Sum.inl D1.leftSample ∧
        (gramCorePathPortImage p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val
          (gramIntrinsicTaggedCorePort_original z)).1∈gramIntrinsicCleanBlockEdges Q D1.unitBlock ∧
        gramSampleEndpointClass Q (gramCorePathPortImage p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val
          (gramIntrinsicTaggedCorePort_original z))=D1.leftSample) ∨
      (gramCorePathDamagedVertexMap p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val=Sum.inr (Sum.inl D1.retainedBlock) ∧
        (gramCorePathPortImage p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val
          (gramIntrinsicTaggedCorePort_original z)).1∈gramIntrinsicCleanBlockEdges Q D1.retainedBlock ∧
        gramSampleEndpointClass Q (gramCorePathPortImage p W B S A π
          (gramIntrinsicTaggedCorePort_attachment z).val
          (gramIntrinsicTaggedCorePort_original z))=D1.freshSample) := by
    rcases hboundary with ⟨hattach,hedge,hclass⟩|⟨hattach,hedge,hclass⟩
    · exact Or.inl ⟨ha.symm.trans hattach,
        Eq.mp (congrArg (fun e : GramSampleEndpoint ((n+1)+2) =>
          e.1∈gramIntrinsicCleanBlockEdges Q D1.unitBlock) ho) hedge,
        (congrArg (gramSampleEndpointClass Q) ho).symm.trans hclass⟩
    · exact Or.inr ⟨ha.symm.trans hattach,
        Eq.mp (congrArg (fun e : GramSampleEndpoint ((n+1)+2) =>
          e.1∈gramIntrinsicCleanBlockEdges Q D1.retainedBlock) ho) hedge,
        (congrArg (gramSampleEndpointClass Q) ho).symm.trans hclass⟩
  have hsel : (A).Selected (gramIntrinsicTaggedCorePort_original z) :=
    (A).cover _ (gramCleanIncidencePortBlock_mem _ a) rfl
  have h:=gramCorePathTaggedReader_pivot_unit_fresh p W B S A π z hsel
    D1.retainedBlock D1.unitBlock D1.leftSample D1.freshSample
    D1.block_ne D1.sample_ne D1.middle hb
  have hN : Eb D.unitBlock=N:=h.1
  have hS : Es D.freshSample=fresh:=h.2
  constructor
  · apply (Eb).injective
    exact hN.trans ((Eb).apply_symm_apply N).symm
  · apply (Es).injective
    exact hS.trans ((Es).apply_symm_apply fresh).symm

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
