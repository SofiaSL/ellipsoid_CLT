import graph.offdiag.gram.fresh.dirty_tagged_segments
import graph.offdiag.gram.cyclic.unit_chart
import graph.offdiag.gram.intrinsic.cyclic_ports
import graph.offdiag.gram.fresh.core_source_ports

/-! # Original-position dirty singleton contraction with actual cyclic ports

The original outgoing edge is noncovered and the original sample is truly
globally singleton. Cyclic reindexing places that same edge at literal last.
Dirty-old status is derived; the collapsed-loop branch is retained. In the
nonloop branch every enriched tag and original endpoint is transported by
the real dirty subdivision and the explicit original cyclic rotation.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable local instance cyclicDirtySingletonQuotientFintype
    {A : Type*} [Finite A] (r : Setoid A) : Fintype (Quotient r) := Fintype.ofFinite _
noncomputable local instance cyclicDirtySingletonCoreFintype {k : ℕ} (p : GramWickPattern k) :
    Fintype (GramIntrinsicCoreVertex p) := Fintype.ofFinite _

section
variable {n : ℕ} (p : GramWickPattern (n+2)) (W : GramPatternPairing p)
variable (i : Fin (n+2)) (hsingle : ∀j,p.sample.r i j→ j=i)
local notation "e" => gramSingletonRotation i
local notation "R" => gramPatternPairingReindex W e (gramSingletonRotation_next i)
local notation "hs" => gramSingletonRotation_preserves_singleton p i hsingle

/-- This is generation of the actual rotated raw, not an assumed kernel. -/
theorem gramCyclicDirtySingleton_rotated_minimal :
    gramMinimalPattern R=(gramMinimalPattern W).cyclicReindex e := by
  apply GramWickPattern.ext
  · exact gramSampleSetoid_reindex_eq W.val e (gramSingletonRotation_next i)
  · exact gramCoordinateSetoid_reindex_eq W.val e

variable (hncovered : i∉gramIntrinsicCoveredEdges (gramMinimalPattern W))
include hncovered

theorem gramCyclicDirtySingleton_rotated_noncovered :
    Fin.last (n+1)∉gramIntrinsicCoveredEdges (gramMinimalPattern R) := by
  rw [gramCyclicDirtySingleton_rotated_minimal p W i]
  intro h
  have hh := (gramIntrinsicCoveredEdges_cyclic_mem (gramMinimalPattern W) e
    (gramSingletonRotation_next i) (Fin.last (n+1))).mp h
  rw [gramSingletonRotation_last] at hh
  exact hncovered hh

/-- Actual oldlast dirty is inferred after the true original rotation. -/
theorem gramCyclicDirtySingletonErased_last_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramCyclicSingletonErasedPattern p W i hsingle) :=
  gramDirtySingletonErased_last_dirty (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered)

/-- The condition deliberately keeps the collapsed dirty-loop branch. -/
def GramCyclicDirtySingletonNonloop : Prop :=
  GramDirtySingletonErasedNonloop (p.cyclicReindex e) R hs

theorem gramCyclicDirtySingleton_loop_or_nonloop :
    Quotient.mk (gramCyclicSingletonErasedPattern p W i hsingle).sample (Fin.last n)=
      Quotient.mk (gramCyclicSingletonErasedPattern p W i hsingle).sample (0 : Fin (n+1)) ∨
        GramCyclicDirtySingletonNonloop p W i hsingle := by
  exact Classical.em _

/-- The literal full-graph subdivision, returned to the original cyclic
coordinates; the erased-old loop branch is still excluded explicitly. -/
noncomputable def gramCyclicDirtySingletonErasedGraphIso
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle) :
    graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramCyclicSingletonErasedPattern p W i hsingle))
      (Sum.inr (gramFreshOldDirtyBlock (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered)) :
          GramIntrinsicDamagedVertex (gramCyclicSingletonErasedPattern p W i hsingle))
      (Sum.inl (Quotient.mk (gramCyclicSingletonErasedPattern p W i hsingle).sample (0 : Fin (n+1)))) ≃g
        gramIntrinsicDamagedGraph (gramMinimalPattern W) := by
  let E := gramDirtySingletonErasedGraphIso (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  have E' : graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramCyclicSingletonErasedPattern p W i hsingle))
      (Sum.inr (gramFreshOldDirtyBlock (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered)) :
          GramIntrinsicDamagedVertex (gramCyclicSingletonErasedPattern p W i hsingle))
      (Sum.inl (Quotient.mk (gramCyclicSingletonErasedPattern p W i hsingle).sample (0 : Fin (n+1)))) ≃g
        gramIntrinsicDamagedGraph ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      graphEdgeSubdivision3 (gramIntrinsicDamagedGraph (gramCyclicSingletonErasedPattern p W i hsingle))
        (Sum.inr (gramFreshOldDirtyBlock (gramCyclicSingletonErasedPattern p W i hsingle)
          (gramCyclicSingletonErasedPairing p W i hsingle)
          (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered)) :
            GramIntrinsicDamagedVertex (gramCyclicSingletonErasedPattern p W i hsingle))
        (Sum.inl (Quotient.mk (gramCyclicSingletonErasedPattern p W i hsingle).sample (0 : Fin (n+1)))) ≃g
          gramIntrinsicDamagedGraph r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans (gramIntrinsicDamagedGraphCyclicIso (gramMinimalPattern W) e (gramSingletonRotation_next i))

noncomputable def gramCyclicDirtySingletonErasedCoreGraphIso
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle) :
    graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramCyclicSingletonErasedPattern p W i hsingle))
      (gramFreshDirtyOldBlockCore (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered))
      (gramFreshDirtyOldTargetCore (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered) hne) ≃g
          gramIntrinsicCoreGraph (gramMinimalPattern W) := by
  let E := gramDirtySingletonErasedCoreGraphIso (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  have E' : graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramCyclicSingletonErasedPattern p W i hsingle))
      (gramFreshDirtyOldBlockCore (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered))
      (gramFreshDirtyOldTargetCore (gramCyclicSingletonErasedPattern p W i hsingle)
        (gramCyclicSingletonErasedPairing p W i hsingle)
        (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered) hne) ≃g
          gramIntrinsicCoreGraph ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      graphEdgeSubdivision3 (gramIntrinsicCoreGraph (gramCyclicSingletonErasedPattern p W i hsingle))
        (gramFreshDirtyOldBlockCore (gramCyclicSingletonErasedPattern p W i hsingle)
          (gramCyclicSingletonErasedPairing p W i hsingle)
          (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered))
        (gramFreshDirtyOldTargetCore (gramCyclicSingletonErasedPattern p W i hsingle)
          (gramCyclicSingletonErasedPairing p W i hsingle)
          (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered) hne) ≃g
            gramIntrinsicCoreGraph r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans (gramIntrinsicCoreGraphCyclicIso (gramMinimalPattern W) e (gramSingletonRotation_next i))

/-- Actual attachments in the nonloop branch, with the original rotation
retained rather than quotienting an unproved free cyclic orbit. -/
noncomputable def gramCyclicDirtySingletonErasedAttachmentEquiv
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle) :
    gramIntrinsicCoreAttachments (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      gramIntrinsicCoreAttachments (gramMinimalPattern W) := by
  let E := gramDirtySingletonErasedAttachmentEquiv (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  let E' : gramIntrinsicCoreAttachments (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      gramIntrinsicCoreAttachments ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      gramIntrinsicCoreAttachments (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        gramIntrinsicCoreAttachments r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans (gramIntrinsicCoreAttachmentCyclicEquiv (gramMinimalPattern W) e
    (gramSingletonRotation_next i))

noncomputable def gramCyclicDirtySingletonErasedTaggedPortEquiv
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle) :
    GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort (gramMinimalPattern W) := by
  let E := gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  let E' : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W) (gramMinimalPairing W) e
    (gramSingletonRotation_next i))

/-- Every original endpoint includes its actual attachment tag's choice
at the subdivided dirty incidence, followed by the original cyclic chart. -/
@[simp] theorem gramCyclicDirtySingletonErasedTaggedPortEquiv_original
    (hne : GramCyclicDirtySingletonNonloop p W i hsingle)
    (z : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle)) :
    gramIntrinsicTaggedCorePort_original
      (gramCyclicDirtySingletonErasedTaggedPortEquiv p W i hsingle hncovered hne z)=
        gramSampleEndpointCyclicEquiv e
          (gramFreshDirtyTaggedEndpoint (gramCyclicSingletonErasedPattern p W i hsingle)
            (gramCyclicSingletonErasedPairing p W i hsingle)
            (gramCyclicDirtySingletonErased_last_dirty p W i hsingle hncovered) z.1.val
              (gramIntrinsicTaggedCorePort_original z)) := by
  let E := gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
    (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne
  let E' : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
      GramIntrinsicTaggedCorePort ((gramMinimalPattern W).cyclicReindex e) :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort r) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  change gramIntrinsicTaggedCorePort_original
    (gramIntrinsicTaggedCorePortCyclicEquiv (gramMinimalPattern W) (gramMinimalPairing W) e
      (gramSingletonRotation_next i) (E' z))=_
  rw [gramIntrinsicTaggedCorePortCyclicEquiv_original]
  apply congrArg (gramSampleEndpointCyclicEquiv e)
  have hcast : gramIntrinsicTaggedCorePort_original (E' z)=
      gramIntrinsicTaggedCorePort_original (E z) :=
    original_port_cast_equiv (gramCyclicDirtySingleton_rotated_minimal p W i) E z
  have horiginal := @gramDirtySingletonErasedTaggedPortEquiv_original n
    (p.cyclicReindex e) R hs
      (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne z
  have hE : E=gramDirtySingletonErasedTaggedPortEquiv (p.cyclicReindex e) R hs
      (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered) hne := rfl
  have hpoint := congrArg
    (fun F : GramIntrinsicTaggedCorePort (gramCyclicSingletonErasedPattern p W i hsingle) ≃
        GramIntrinsicTaggedCorePort (gramMinimalPattern R) =>
      gramIntrinsicTaggedCorePort_original (F z)) hE
  change gramIntrinsicTaggedCorePort_original (E' z)=
    gramFreshDirtyTaggedEndpoint
      (gramFreshSingletonErasedPattern (p.cyclicReindex e) R hs)
      (gramFreshSingletonErasedPairing (p.cyclicReindex e) R hs)
      (gramDirtySingletonErased_last_dirty (p.cyclicReindex e) R hs
        (gramCyclicDirtySingleton_rotated_noncovered p W i hncovered)) z.1.val
        (gramIntrinsicTaggedCorePort_original z)
  exact hcast.trans (hpoint.trans horiginal)

/-- Declared coordinate pairs need no intrinsic-oldclean test under the
original-position contraction: the full coordinate-class equivalence survives. -/
noncomputable def gramCyclicDirtySingletonErasedCoordinateEquiv :
    Quotient (gramCyclicSingletonErasedPattern p W i hsingle).coordinate ≃
      Quotient (gramMinimalPattern W).coordinate := by
  let E := gramDirtySingletonErasedCoordinateClassEquiv (p.cyclicReindex e) R hs
  let E' : Quotient (gramCyclicSingletonErasedPattern p W i hsingle).coordinate ≃
      Quotient ((gramMinimalPattern W).cyclicReindex e).coordinate :=
    (congrArg (fun r : GramWickPattern (n+2) =>
      Quotient (gramCyclicSingletonErasedPattern p W i hsingle).coordinate ≃
        Quotient r.coordinate) (gramCyclicDirtySingleton_rotated_minimal p W i)).mp E
  exact E'.trans ((gramMinimalPattern W).cyclicCoordinateEquiv e)

end
end EllipsoidFitting.Graph.CompressedLiftGram
