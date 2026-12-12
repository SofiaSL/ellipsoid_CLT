import graph.graph.marked_edge_segments_iso
import graph.offdiag.gram.physical_edge_segment_relation
import graph.offdiag.gram.fresh.clean_attachments
import graph.offdiag.gram.normalization_mark_maps

/-!
# Dirty strip normal form

This module collects the following parts, each in its own section:

- `dirty_segments`: True segment transport under an actual dirty nonloop split
- `dirty_segment_mass`: True segment transport under an actual dirty nonloop split
- `dirty_strip_normal_form`: The computed strip mask under a genuine dirty subdivision
-/

/-! ## `dirty_segments` -/

section

/-! # True segment transport under an actual dirty nonloop split

The original dirty incidence is replaced by its literal three-edge chain.
Actual enriched attachments are exactly the old ones. These equivalences
use actual physical-edge components, with no independently supplied labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "Mo" => (fun x : GramIntrinsicCoreVertex old=>x∈gramIntrinsicCoreAttachments old)
local notation "Mn" => (fun x : GramIntrinsicCoreVertex new=>x∈gramIntrinsicCoreAttachments new)
local notation "f" => gramFreshDirtyCoreGraphIso p W π hd hne
include hd hne

 theorem gramFreshDirtyCore_subdivision_edge :
    (gramIntrinsicCoreGraph old).Adj oldB oldS:=
  gramFreshDirtySubdivision_old_edge p W hd

 theorem gramFreshDirtyCore_subdivision_marks (v : GramIntrinsicCoreVertex old ⊕ Fin 2) :
    graphSubdivisionMarks Mo v ↔ Mn (f v) := by
  cases v with
  | inl x => exact (gramFreshDirtyCoreAttachments_old p W π hd hne x).symm
  | inr i =>
    exact iff_of_false (fun h => h)
      (gramFreshDirtyCoreAttachments_new_not p W π hd hne i)

 noncomputable def gramFreshDirtySegmentEquiv :
    GramIntrinsicCoreSegmentClass old ≃ GramIntrinsicCoreSegmentClass new:=
  (gramIntrinsicCorePhysicalSegmentEquiv old).symm.trans
    ((graphSubdivisionMarkedSegmentEquiv (gramIntrinsicCoreGraph old)
      (gramFreshDirtyCore_subdivision_edge p W hd hne) Mo).symm.trans
      ((graphMarkedEdgeSegmentIso f (graphSubdivisionMarks Mo) Mn
        (gramFreshDirtyCore_subdivision_marks p W π hd hne)).trans
          (gramIntrinsicCorePhysicalSegmentEquiv new)))

 theorem gramFreshDirtySegmentClass_card_eq :
    Nat.card (GramIntrinsicCoreSegmentClass old)=Nat.card (GramIntrinsicCoreSegmentClass new):=
  Nat.card_congr (gramFreshDirtySegmentEquiv p W π hd hne)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_segment_mass` -/

section

/-! # True segment transport under an actual dirty nonloop split

The original dirty incidence is replaced by its literal three-edge chain.
Actual enriched attachments are exactly the old ones. These equivalences
use actual physical-edge components, with no independently supplied labels.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable local instance freshDirtyMassFiniteFintype {T : Type*} [Finite T] : Fintype T:=Fintype.ofFinite T

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
variable (π : Equiv.Perm (Fin 2))
variable (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
variable (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
  Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "f" => gramFreshDirtyCoreGraphIso p W π hd hne

local notation "E" => gramFreshDirtySegmentEquiv p W π hd hne
local notation "hab" => gramFreshDirtyCore_subdivision_edge p W hd hne

 noncomputable def gramFreshDirtyPhysicalEdgeCollapse (e : GramIntrinsicCorePhysicalEdge new) :
    GramIntrinsicCorePhysicalEdge old:=
  graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab ((f).mapEdgeSet.symm e)

 theorem gramFreshDirtySegmentEquiv_symm_at_edge (e : GramIntrinsicCorePhysicalEdge new) :
    (E).symm (gramIntrinsicCorePhysicalEdgeSegment new e)=
      gramIntrinsicCorePhysicalEdgeSegment old (gramFreshDirtyPhysicalEdgeCollapse p W π hd hne e) := by
  rw [←gramIntrinsicCorePhysicalSegmentEquiv_mk new e]
  simp only [gramFreshDirtySegmentEquiv,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  rfl

 noncomputable def gramFreshDirtySegmentPhysicalFiberEquiv (C : GramIntrinsicCoreSegmentClass old) :
    GramIntrinsicSegmentPhysicalEdge new (E C) ≃
      {e : (graphEdgeSubdivision3 (gramIntrinsicCoreGraph old) oldB oldS).edgeSet //
        gramIntrinsicCorePhysicalEdgeSegment old
          (graphSubdivisionEdgeCollapse (gramIntrinsicCoreGraph old) hab e)=C}:=
  Equiv.subtypeEquiv (f).mapEdgeSet.symm (fun e=>by
    change gramIntrinsicCorePhysicalEdgeSegment new e=E C ↔
      gramIntrinsicCorePhysicalEdgeSegment old (gramFreshDirtyPhysicalEdgeCollapse p W π hd hne e)=C
    rw [←gramFreshDirtySegmentEquiv_symm_at_edge p W π hd hne e]
    exact ⟨fun h=>by rw [h,Equiv.symm_apply_apply],fun h=>by
      apply (E).symm.injective
      simpa only [Equiv.symm_apply_apply] using h⟩)

 theorem gramFreshDirtySegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass old) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (E C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old C)+
        if gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
          then 2 else 0 := by
  rw [Nat.card_congr (gramFreshDirtySegmentPhysicalFiberEquiv p W π hd hne C)]
  have h := graphSubdivisionEdgeCollapse_label_fiber_card (gramIntrinsicCoreGraph old) hab
    (gramIntrinsicCorePhysicalEdgeSegment old) C
  by_cases hC : gramIntrinsicCorePhysicalEdgeSegment old
      (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)=C
  · simpa only [ite_eq_left hC] using h
  · simpa only [ite_eq_right hC] using h

 theorem gramFreshDirtySegmentPhysicalEdge_card_other (C : GramIntrinsicCoreSegmentClass old)
    (hC : gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)≠C) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new (E C))=Nat.card (GramIntrinsicSegmentPhysicalEdge old C):=by
  rw [gramFreshDirtySegmentPhysicalEdge_card p W π hd hne C,ite_eq_right hC,Nat.add_zero]

 theorem gramFreshDirtySegmentPhysicalEdge_card_selected :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new
      (E (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCorePhysicalEdgeSegment old (⟨s(oldB,oldS),hab⟩ : GramIntrinsicCorePhysicalEdge old)))+2:=by
  rw [gramFreshDirtySegmentPhysicalEdge_card p W π hd hne,ite_eq_left rfl]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_normal_form` -/

section

/-! # The computed strip mask under a genuine dirty subdivision

The actual selected physical segment grows by two incidences. Its
canonical terminal base stays fixed in the long branch and its extension
count rises by one. Every other actual component keeps its complete
normal form; no mask or component label is supplied independently.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (π : Equiv.Perm (Fin 2))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "hab" => gramFreshDirtyCore_subdivision_edge p W hd hne
local notation "E" => gramFreshDirtySegmentEquiv p W π hd hne
local notation "selected" => gramIntrinsicCorePhysicalEdgeSegment old
  (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old)

theorem gramFreshDirtySegmentStripLength_other (C : GramIntrinsicCoreSegmentClass old)
    (hC : selected≠C) :
    gramIntrinsicSegmentStripLength new (E C)=gramIntrinsicSegmentStripLength old C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact gramFreshDirtySegmentPhysicalEdge_card_other p W π hd hne C hC

/-- The unrestricted dirty stream is the genuine long-component branch. -/
theorem gramFreshDirtySegmentStripLength_selected
    (hL : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge old selected)) :
    (gramIntrinsicSegmentStripLength new (E selected)).base=
        (gramIntrinsicSegmentStripLength old selected).base ∧
      (gramIntrinsicSegmentStripLength new (E selected)).units=
        (gramIntrinsicSegmentStripLength old selected).units+1 := by
  have hcard := gramFreshDirtySegmentPhysicalEdge_card_selected p W π hd hne
  have hn : gramIntrinsicSegmentStripLength new (E selected)=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge old selected)+2) (by omega) := by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode]
    exact hcard
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _
    (gramIntrinsicSegmentPhysicalEdge_card_pos old selected) hL

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
