import graph.offdiag.gram.safe.unit
import graph.offdiag.gram.core.path_graph_iso
import graph.offdiag.gram.core.path_endpoint_ports
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Unit forward

This module collects the following parts, each in its own section:

- `unit_forward_graph`: Genuine original graph reconstruction at a safe clean pivot
- `unit_forward_core`: Original core, marks and reconstructed tagged ports at a safe pivot
-/

/-! ## `unit_forward_graph` -/

section

/-! # Genuine original graph reconstruction at a safe clean pivot

The reconstructed pattern equality supplies only literal quotient type
transport. The actual full damaged graph is the proved clean-incidence
subdivision, with no old-core or full-core-normalization hypothesis.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeGraphQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _

namespace GramSafePatternEq
variable {k : ℕ} {p q : GramWickPattern k}

noncomputable def sampleEquiv (h : p=q) : Quotient p.sample≃Quotient q.sample := by
  cases h
  exact Equiv.refl _

@[simp] theorem sampleEquiv_mk (h : p=q) (i : Fin k) :
    sampleEquiv h (Quotient.mk p.sample i)=Quotient.mk q.sample i := by
  cases h
  rfl

noncomputable def coordinateEquiv (h : p=q) : Quotient p.coordinate≃Quotient q.coordinate := by
  cases h
  exact Equiv.refl _

@[simp] theorem coordinateEquiv_mk (h : p=q) (i : GramCoordinateOccurrence k) :
    coordinateEquiv h (Quotient.mk p.coordinate i)=Quotient.mk q.coordinate i := by
  cases h
  rfl

noncomputable def cleanBlockEquiv (h : p=q) : GramIntrinsicCleanBlocks p≃GramIntrinsicCleanBlocks q := by
  cases h
  exact Equiv.refl _

theorem cleanBlockEquiv_classes (h : p=q) (B : GramIntrinsicCleanBlocks p) :
    (cleanBlockEquiv h B).val=B.val.image (coordinateEquiv h) := by
  cases h
  simp [cleanBlockEquiv,coordinateEquiv]

noncomputable def damagedGraphIso (h : p=q) :
    gramIntrinsicDamagedGraph p≃g gramIntrinsicDamagedGraph q := by
  cases h
  exact SimpleGraph.Iso.refl

@[simp] theorem damagedGraphIso_sample (h : p=q) (S : Quotient p.sample) :
    damagedGraphIso h (.inl S)=.inl (sampleEquiv h S) := by
  cases h
  rfl

@[simp] theorem damagedGraphIso_clean (h : p=q) (B : GramIntrinsicCleanBlocks p) :
    damagedGraphIso h (.inr (.inl B))=.inr (.inl (cleanBlockEquiv h B)) := by
  cases h
  rfl

end GramSafePatternEq

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
include L p W hmin B N hne X hneighbors hN A hroot

/-- Unconditional full graph reconstruction. No core membership is
inferred here from intrinsic segment degree or a hanging-tree premise. -/
noncomputable def forwardGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramCorePathRestrictedOldPattern L p W N hN))
      (.inr (.inl (oldBlock L p W hmin B N hne X hneighbors hN A hroot)))
      (.inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass) ≃g
        gramIntrinsicDamagedGraph p :=
  (gramCorePathGraphIso (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A)).trans
      (GramSafePatternEq.damagedGraphIso (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot))

/-- The typed transport on all original coordinate occurrences is
literal identity on their original edge and coordinate-port addresses. -/
theorem forward_coordinate_mk (c : GramCoordinateOccurrence (k+2)) :
    GramSafePatternEq.coordinateEquiv
      (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot)
      (Quotient.mk (forwardPattern L p W hmin B N hne X hneighbors hN A hroot).coordinate c)=
        Quotient.mk p.coordinate c := GramSafePatternEq.coordinateEquiv_mk _ c

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `unit_forward_core` -/

section

/-! # Original core, marks and reconstructed tagged ports at a safe pivot

The OLD actual core-edge membership assumptions are explicit and separate
from intrinsic segment degree. The actual graph operation and raw rebuild
need neither assumption. Pattern equality transports every reconstructed
original tag, retaining duplicate attachment tags and literal endpoints.
This is not an old-to-new tagged-port naturality claim under subdivision.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance safeCoreQuotientFintype
    {Y : Type*} [Finite Y] (r : Setoid Y) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance safeCoreVertexFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

namespace GramSafePatternEq
variable {k : ℕ} {p q : GramWickPattern k}

noncomputable def coreGraphIso (h : p=q) : gramIntrinsicCoreGraph p≃g gramIntrinsicCoreGraph q := by
  cases h
  exact SimpleGraph.Iso.refl

theorem coreAttachments_mem_iff (h : p=q) (v : GramIntrinsicCoreVertex p) :
    coreGraphIso h v∈gramIntrinsicCoreAttachments q ↔ v∈gramIntrinsicCoreAttachments p := by
  cases h
  rfl

noncomputable def attachmentEquiv (h : p=q) :
    ↥(gramIntrinsicCoreAttachments p)≃↥(gramIntrinsicCoreAttachments q) := by
  cases h
  exact Equiv.refl _

noncomputable def taggedPortEquiv (h : p=q) :
    GramIntrinsicTaggedCorePort p≃GramIntrinsicTaggedCorePort q := by
  cases h
  exact Equiv.refl _

/-- Reconstructed-forward to ORIGINAL transport retains the literal
original endpoint and each duplicate attachment tag. -/
@[simp] theorem taggedPortEquiv_original (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_original (taggedPortEquiv h z)=
      gramIntrinsicTaggedCorePort_original z := by
  cases h
  rfl

@[simp] theorem taggedPortEquiv_attachment (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePort_attachment (taggedPortEquiv h z)=
      coreGraphIso h (gramIntrinsicTaggedCorePort_attachment z) := by
  cases h
  rfl

end GramSafePatternEq

namespace GramSafeUnitErasure
variable {k : ℕ} (L : FiniteDoubleGap.Layout k) (p : GramWickPattern (k+2))
  (W : GramPatternPairing p) (hmin : gramMinimalPattern W=p)
  (B N : GramIntrinsicCleanBlocks p) (hne : B≠N) (X : Quotient p.sample)
  (hneighbors : (gramIntrinsicDamagedGraph p).neighborFinset (.inl X)=
    {Sum.inr (Sum.inl B),Sum.inr (Sum.inl N)})
  (hN : gramIntrinsicCleanBlockEdges p N={FiniteDoubleGap.left L,FiniteDoubleGap.right L})
  (A : GramCorePathBoundary p N X)
  (hroot : retainedSample L p W hmin B N hne X hneighbors hN A∉
    gramActiveSamples p (gramIntrinsicCleanBlockEdges p B))
include L p W hmin B N hne X hneighbors hN A hroot

/-- Exact reconstructed-target tag transport. OLD tags across the
subdivision require the additional literal selected-endpoint map; that
separate map is not replaced by this equality transport. -/
noncomputable def reconstructedTaggedPortEquiv :
    GramIntrinsicTaggedCorePort (forwardPattern L p W hmin B N hne X hneighbors hN A hroot)≃
      GramIntrinsicTaggedCorePort p :=
  GramSafePatternEq.taggedPortEquiv (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot)

@[simp] theorem reconstructedTaggedPort_original
    (z : GramIntrinsicTaggedCorePort (forwardPattern L p W hmin B N hne X hneighbors hN A hroot)) :
    gramIntrinsicTaggedCorePort_original
      (reconstructedTaggedPortEquiv L p W hmin B N hne X hneighbors hN A hroot z)=
        gramIntrinsicTaggedCorePort_original z :=
  GramSafePatternEq.taggedPortEquiv_original _ z

variable
  (hBc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inr (.inl (oldBlock L p W hmin B N hne X hneighbors hN A hroot))))
  (hSc : GramIntrinsicBridgeCore (gramCorePathRestrictedOldPattern L p W N hN)
    (.inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass))
include hBc hSc

/-- Conditional induced-core reconstruction. BOTH genuine OLD core-edge
memberships are visible; neither is inferred from intrinsic degree2. -/
noncomputable def forwardCoreGraphIso :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramCorePathRestrictedOldPattern L p W N hN))
      (⟨.inr (.inl (oldBlock L p W hmin B N hne X hneighbors hN A hroot)),hBc⟩ :
        GramIntrinsicCoreVertex (gramCorePathRestrictedOldPattern L p W N hN))
      (⟨.inl (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass,hSc⟩ :
        GramIntrinsicCoreVertex (gramCorePathRestrictedOldPattern L p W N hN)) ≃g
          gramIntrinsicCoreGraph p :=
  (gramCorePathCoreGraphIso (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A) hBc hSc).trans
      (GramSafePatternEq.coreGraphIso (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot))

theorem forwardCoreAttachments_old
    (y : GramIntrinsicCoreVertex (gramCorePathRestrictedOldPattern L p W N hN)) :
    forwardCoreGraphIso L p W hmin B N hne X hneighbors hN A hroot hBc hSc (.inl y)∈
      gramIntrinsicCoreAttachments p ↔
        y∈gramIntrinsicCoreAttachments (gramCorePathRestrictedOldPattern L p W N hN) := by
  change GramSafePatternEq.coreGraphIso
      (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot)
      (gramCorePathCoreGraphIso (gramCorePathRestrictedOldEnvelope L p)
        (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
        (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
        (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
        (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
        (gramCorePathFreshPermutation L p W N hN X A) hBc hSc (.inl y))∈
      gramIntrinsicCoreAttachments p ↔ _
  refine (GramSafePatternEq.coreAttachments_mem_iff
    (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot) _).trans ?_
  exact gramCorePathCoreAttachments_old (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A) hBc hSc y

theorem forwardCoreAttachments_new_not (i : Fin 2) :
    forwardCoreGraphIso L p W hmin B N hne X hneighbors hN A hroot hBc hSc (.inr i)∉
      gramIntrinsicCoreAttachments p := by
  change GramSafePatternEq.coreGraphIso
      (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot)
      (gramCorePathCoreGraphIso (gramCorePathRestrictedOldEnvelope L p)
        (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
        (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
        (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
        (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
        (gramCorePathFreshPermutation L p W N hN X A) hBc hSc (.inr i))∉
      gramIntrinsicCoreAttachments p
  apply (not_congr (GramSafePatternEq.coreAttachments_mem_iff
    (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot) _)).mpr
  exact gramCorePathCoreAttachments_new_not (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A) hBc hSc i

noncomputable def forwardAttachmentEquiv :
    ↥(gramIntrinsicCoreAttachments (gramCorePathRestrictedOldPattern L p W N hN))≃
      ↥(gramIntrinsicCoreAttachments p) :=
  (gramCorePathCoreAttachmentEquiv (gramCorePathRestrictedOldEnvelope L p)
    (gramCorePathRestrictedOldEnvelopePairing L p W N hN)
    (oldBlock L p W hmin B N hne X hneighbors hN A hroot)
    (retainedPair L p W hmin B N hne X hneighbors hN A).sampleClass
    (oldBoundary L p W hmin B N hne X hneighbors hN A hroot)
    (gramCorePathFreshPermutation L p W N hN X A) hBc hSc).trans
      (GramSafePatternEq.attachmentEquiv (forwardPattern_eq L p W hmin B N hne X hneighbors hN A hroot))

end GramSafeUnitErasure
end EllipsoidFitting.Graph.CompressedLiftGram

end
