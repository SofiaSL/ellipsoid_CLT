import graph.offdiag.gram.dirty.target_old_root
import graph.offdiag.gram.last.tagged
import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.dirty.root_segment_domain
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata
import graph.offdiag.gram.intrinsic.reflected_segments
import graph.offdiag.gram.ordered.dirty_singleton_family

/-!
# Last

This module collects the following parts, each in its own section:

- `last_reader`: An independent actual last-rooted dirty-strip reader
- `last_reader_length`: The actual dirty reader extends its active physical segment
- `last_root_reflection`: Literal last-rooted source-to-target normalization
-/

/-! ## `last_reader` -/

section

/-! # An independent actual last-rooted dirty-strip reader

One proper old tagged word and its Fin2 orientation determine the fresh
mate insertion and the output's actual root normalization. All-core
membership, deficit and finite-label weight follow from the genuine
dirty nonloop subdivision. No output word or chart address is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
  (π : Equiv.Perm (Fin 2))

local notation "Q" => gramFreshInsertedPattern p W π
local notation "U" => gramFreshInsertedPairing p W π
local notation "znew" => gramFreshDirtyTaggedCorePortEquiv p W π hd hne z
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original znew)
local notation "r" => gramSingletonRotation i

/-- The input tag is literally over old-last; the output last-root
rotation is computed from the real attachment-dependent endpoint map. -/
noncomputable def gramCanonicalDirtyLastReader
    (_hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    GramActualTaggedLastRootConfiguration (n+1) :=
  let Y : GramMinimalConfiguration (n+2) :=
    gramMinimalConfigurationReindex (⟨Q,U,rfl⟩ : GramMinimalConfiguration (n+2))
      r (gramSingletonRotation_next i)
  ⟨Y,⟨(gramIntrinsicTaggedCorePortCyclicEquiv Q U r
    (gramSingletonRotation_next i)).symm znew,
    gramCleanRoot_pullback_last Q U i znew rfl⟩⟩

theorem gramCanonicalDirtyLastReader_raw
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne π hzlast).1=
      gramRawPairingReindex (gramFreshInsert n π W.val)
        (gramSingletonRotation
          (gramFreshDirtyTaggedEndpoint p W hd z.1.val
            (gramIntrinsicTaggedCorePort_original z)).1) := rfl

/-- The real forward reader remains all-core when its genuine old word
is all-core. Both inserted vertices lie on the actual protected core. -/
theorem gramCanonicalDirtyLastReader_all_core
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hfull : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern W),
      GramIntrinsicBridgeCore (gramMinimalPattern W) v) :
    ∀v : GramIntrinsicDamagedVertex (gramCanonicalDirtyLastReader p W z hd hne π hzlast).1.1,
      GramIntrinsicBridgeCore (gramCanonicalDirtyLastReader p W z hd hne π hzlast).1.1 v := by
  intro v
  apply (gramIntrinsicBridgeCore_cyclic_iff Q r (gramSingletonRotation_next i) v).mpr
  obtain ⟨u,hu⟩ := (gramFreshDirtyGraphIso p W π hd hne).surjective
    (gramIntrinsicDamagedVertexCyclicEquiv Q r (gramSingletonRotation_next i) v)
  rw [←hu]
  cases u with
  | inl u =>
    exact (gramFreshDirtyBridgeCore_old_iff p W π hd hne u).mpr (hfull u)
  | inr j => exact gramFreshDirtyBridgeCore_new p W π hd hne j

theorem gramCanonicalDirtyLastReader_deficit
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    gramDimensionDeficit (gramCanonicalDirtyLastReader p W z hd hne π hzlast).1.1=
      gramDimensionDeficit (gramMinimalPattern W) := by
  change gramDimensionDeficit ((Q).cyclicReindex r)=_
  rw [gramDimensionDeficit_cyclicReindex,gramFreshInsert_deficit]

/-- The computed normalization changes no finite-label weight. -/
theorem gramCanonicalDirtyLastReader_weight
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) (d m : ℕ) :
    gramGeneratedColorWeight
        (gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne π hzlast).1) d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramGeneratedColorWeight W.val d m := by
  have hr := gramMinimalColorWeight_reindex (⟨Q,U,rfl⟩ : GramMinimalConfiguration (n+2))
    r (gramSingletonRotation_next i) d m
  simp only [gramMinimalColorWeight_eq_generated] at hr
  change gramGeneratedColorWeight
      (gramRawPairingReindex (gramFreshInsert n π W.val) r) d m=
        gramGeneratedColorWeight (gramFreshInsert n π W.val) d m at hr
  change gramGeneratedColorWeight
      (gramRawPairingReindex (gramFreshInsert n π W.val) r) d m=_
  exact hr.trans (gramFreshGeneratedColorWeight n π W.val d m)

/-- At a fixed proper old tagged word the orientation symbol is recovered
from the actual output raw pairing. The root endpoint map is independent
of that orientation. -/
theorem gramCanonicalDirtyLastReader_orientation_injective
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    Function.Injective (fun σ : Equiv.Perm (Fin 2) =>
      gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne σ hzlast).1) := by
  intro σ τ h
  change gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne σ hzlast).1=
    gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne τ hzlast).1 at h
  rw [gramCanonicalDirtyLastReader_raw,gramCanonicalDirtyLastReader_raw] at h
  have hh := congrArg (fun P : GramRawPairing (n+2) =>
    gramRawPairingReindex P
      (gramSingletonRotation
        (gramFreshDirtyTaggedEndpoint p W hd z.1.val
          (gramIntrinsicTaggedCorePort_original z)).1).symm) h
  have hraw : gramFreshInsert n σ W.val=gramFreshInsert n τ W.val := by
    simpa only [gramRawPairingReindex_symm] using hh
  exact congrArg Prod.fst (@gramFreshInsert_joint_injective n (σ,W.val) (τ,W.val) hraw)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_length` -/

section

/-! # The actual dirty reader extends its active physical segment

Both literal sides of the old last dirty edge lie in the same true
segment through its unmarked nonloop block. Thus the exact selected +2
fiber ledger applies even to a source-rooted tag. Actual cyclic root
normalization preserves the whole physical length.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
  (π : Equiv.Perm (Fin 2))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
  (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "oldB" => gramFreshDirtyOldBlockCore p W hd
local notation "oldS" => gramFreshDirtyOldTargetCore p W hd hne
local notation "hab" => gramFreshDirtyCore_subdivision_edge p W hd hne
local notation "selected" => gramIntrinsicCorePhysicalEdgeSegment old
  (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old)
local notation "T" => gramFreshDirtyTaggedCorePortEquiv p W π hd hne

include hz
include π in
theorem gramFreshDirtyTaggedPort_root_segment :
    gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)=selected := by
  let e : gramIntrinsicDirtyOriginalEdges old := ⟨Fin.last n,hd⟩
  have hnl : ¬GramIntrinsicDirtyLoop old e := by
    change Quotient.mk (old).sample (Fin.last n)≠Quotient.mk (old).sample (nextIndex (Fin.last n))
    simpa only [nextIndex_last] using hne
  have hb : oldB=gramIntrinsicCoreDirtyBlockVertex old e := Subtype.ext rfl
  have hUnmarked : oldB∉gramIntrinsicCoreAttachments old := by
    rw [hb]
    exact gramIntrinsicDirtyNonloopBlock_not_attachment old (gramMinimalPairing W) (by omega) e hnl
  have hblock : gramIntrinsicDamagedBlockOfEdge old (Fin.last n)=gramFreshOldDirtyBlock p W hd :=
    gramIntrinsicDamagedBlock_mem_unique old (gramMinimalPairing W) _ _ _
      (gramIntrinsicDamagedBlockOfEdge_mem old _) (Finset.mem_singleton_self _)
  have hRoot : oldB∈(gramIntrinsicTaggedCorePortPhysicalEdge old z).val := by
    have hm : (oldB).val∈Sym2.map Subtype.val (gramIntrinsicTaggedCorePortPhysicalEdge old z).val := by
      rw [gramIntrinsicTaggedCorePortPhysicalEdge_ambient]
      unfold gramIntrinsicEndpointEdge
      rw [hz,hblock]
      exact Sym2.mem_iff.mpr (Or.inr rfl)
    obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hm
    have hvB : v=oldB := Subtype.ext he
    exact hvB ▸ hv
  have hSel : oldB∈(Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old).val :=
    Sym2.mem_iff.mpr (Or.inl rfl)
  have hr : (graphMarkedEdgeSetoid (gramIntrinsicCoreGraph old)
      (fun v=>v∈gramIntrinsicCoreAttachments old)).r
        (gramIntrinsicTaggedCorePortPhysicalEdge old z)
        (Subtype.mk s(oldB,oldS) hab : GramIntrinsicCorePhysicalEdge old) :=
    Relation.EqvGen.rel _ _ ⟨oldB,hUnmarked,hRoot,hSel⟩
  rw [←gramIntrinsicTaggedCorePortPhysicalEdge_segment]
  exact (gramIntrinsicCorePhysicalEdgeSegment_relation_iff old _ _).mp hr

theorem gramFreshDirtyTaggedPort_root_length :
    Nat.card (GramIntrinsicSegmentPhysicalEdge new
      (gramIntrinsicCoreBoundarySegmentProjection new (gramIntrinsicTaggedCorePortBoundary new (T z))))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)))+2 := by
  rw [gramFreshDirtyTaggedPort_segment,gramFreshDirtyTaggedPort_root_segment p W z π hd hne hz]
  exact gramFreshDirtySegmentPhysicalEdge_card_selected p W π hd hne

local notation "U" => gramFreshInsertedPairing p W π
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv new U r (gramSingletonRotation_next i)
local notation "X" => gramCanonicalDirtyLastReader p W z hd hne π hz

theorem gramCanonicalDirtyLastReader_root_length :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
      (gramIntrinsicCoreBoundarySegmentProjection (X).1.1
        (gramIntrinsicTaggedCorePortBoundary (X).1.1 (X).2.val)))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old
        (gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)))+2 := by
  have hseg := gramIntrinsicTaggedCorePort_segment_cyclic new r (gramSingletonRotation_next i) U
    ((E).symm (T z))
  rw [Equiv.apply_symm_apply] at hseg
  have hlen := gramIntrinsicSegmentPhysicalEdge_card_cyclic new r (gramSingletonRotation_next i)
    (gramIntrinsicCoreBoundarySegmentProjection ((new).cyclicReindex r)
      (gramIntrinsicTaggedCorePortBoundary ((new).cyclicReindex r) ((E).symm (T z))))
  rw [←hseg] at hlen
  exact hlen.trans (gramFreshDirtyTaggedPort_root_length p W z π hd hne hz)

theorem gramCanonicalDirtyLastReader_root_long
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge old
      (gramIntrinsicCoreBoundarySegmentProjection old (gramIntrinsicTaggedCorePortBoundary old z)))) :
    4 < Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
      (gramIntrinsicCoreBoundarySegmentProjection (X).1.1
        (gramIntrinsicTaggedCorePortBoundary (X).1.1 (X).2.val))) := by
  rw [gramCanonicalDirtyLastReader_root_length]
  omega

end

/-- The enabled-root reader derives its nonloop condition from its true
physical length. A stream record does not supply that test as a field. -/
noncomputable def gramCanonicalDirtyLongLastReader {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
      (gramIntrinsicCoreBoundarySegmentProjection (gramMinimalPattern W)
        (gramIntrinsicTaggedCorePortBoundary (gramMinimalPattern W) z))))
    (π : Equiv.Perm (Fin 2)) : GramActualTaggedLastRootConfiguration (n+1) :=
  gramCanonicalDirtyLastReader p W z hd
    (gramIntrinsicDirtyTaggedRoot_nonloop_of_long (gramMinimalPattern W) (gramMinimalPairing W) z
      (by rw [hz];exact hd) hz hl) π hz

theorem gramCanonicalDirtyLongLastReader_root_long {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hl : 2 < Nat.card (GramIntrinsicSegmentPhysicalEdge (gramMinimalPattern W)
      (gramIntrinsicCoreBoundarySegmentProjection (gramMinimalPattern W)
        (gramIntrinsicTaggedCorePortBoundary (gramMinimalPattern W) z))))
    (π : Equiv.Perm (Fin 2)) :
    4 < Nat.card (GramIntrinsicSegmentPhysicalEdge
      (gramCanonicalDirtyLongLastReader p W z hd hz hl π).1.1
      (gramIntrinsicCoreBoundarySegmentProjection
        (gramCanonicalDirtyLongLastReader p W z hd hz hl π).1.1
        (gramIntrinsicTaggedCorePortBoundary
          (gramCanonicalDirtyLongLastReader p W z hd hz hl π).1.1
          (gramCanonicalDirtyLongLastReader p W z hd hz hl π).2.val))) :=
  gramCanonicalDirtyLastReader_root_long p W z π hd
    (gramIntrinsicDirtyTaggedRoot_nonloop_of_long (gramMinimalPattern W) (gramMinimalPairing W) z
      (by rw [hz];exact hd) hz hl) hz hl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_root_reflection` -/

section

/-! # Literal last-rooted source-to-target normalization

Reflecting the actual last-rooted word sends its root to zero and swaps
the endpoint side. The fixed zero-to-last equivalence then restores the
last root. Its raw decoder and inverse use fixed literal permutations;
there is no independent rotation address or free-action premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramActualTaggedLastReflectionToZeroEquiv (n : ℕ) :
    GramActualTaggedLastRootConfiguration n ≃ GramActualTaggedRootConfiguration (n+1) :=
  Equiv.sigmaCongr (gramMinimalConfigurationReflectionEquiv (n+1)) (fun A => by
    let E := gramIntrinsicTaggedCorePortReflectionEquiv A.1 A.2.val
    exact Equiv.subtypeEquiv E.symm (fun z => by
      have h := congrArg Prod.fst
        (gramIntrinsicTaggedCorePortReflectionEquiv_symm_original A.1 A.2.val z)
      change (gramIntrinsicTaggedCorePort_original (E.symm z)).1=
        Fin.rev (gramIntrinsicTaggedCorePort_original z).1 at h
      constructor
      · intro hz
        exact h.trans ((congrArg (fun j : Fin (n+1) => Fin.rev j) hz).trans
          (by simp only [Fin.rev_last]))
      · intro hz
        have hh := congrArg Fin.rev (h.symm.trans hz)
        simpa only [Fin.rev_rev,Fin.rev_zero] using hh))

theorem gramActualTaggedLastReflectionToZeroEquiv_side (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicTaggedCorePort_original
      ((gramActualTaggedLastReflectionToZeroEquiv n X).2.val)).2=
      Fin.rev (gramIntrinsicTaggedCorePort_original X.2.val).2 := by
  change (gramIntrinsicTaggedCorePort_original
    ((gramIntrinsicTaggedCorePortReflectionEquiv X.1.1 X.1.2.val).symm X.2.val)).2=_
  exact congrArg Prod.snd
    (gramIntrinsicTaggedCorePortReflectionEquiv_symm_original X.1.1 X.1.2.val X.2.val)

theorem gramActualTaggedLastRootEquiv_side (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicTaggedCorePort_original ((gramActualTaggedLastRootEquiv n X).2.val)).2=
      (gramIntrinsicTaggedCorePort_original X.2.val).2 := by
  let e := finCycle (Fin.last n)
  let E := gramIntrinsicTaggedCorePortCyclicEquiv X.1.1 X.1.2.val e
    (finCycle_nextIndex (Fin.last n))
  have h := congrArg Prod.snd
    (gramIntrinsicTaggedCorePortCyclicEquiv_symm_original X.1.1 X.1.2.val e
      (finCycle_nextIndex (Fin.last n)) X.2.val)
  change (gramIntrinsicTaggedCorePort_original (E.symm X.2.val)).2=_
  change (gramIntrinsicTaggedCorePort_original (E.symm X.2.val)).2=
    (gramIntrinsicTaggedCorePort_original X.2.val).2 at h
  exact h

theorem gramActualTaggedLastRootEquiv_symm_side (n : ℕ)
    (X : GramActualTaggedRootConfiguration (n+1)) :
    (gramIntrinsicTaggedCorePort_original ((gramActualTaggedLastRootEquiv n).symm X).2.val).2=
      (gramIntrinsicTaggedCorePort_original X.2.val).2 := by
  have h := gramActualTaggedLastRootEquiv_side n ((gramActualTaggedLastRootEquiv n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

noncomputable def gramActualTaggedLastSideReflection (n : ℕ) :
    GramActualTaggedLastRootConfiguration n ≃ GramActualTaggedLastRootConfiguration n :=
  (gramActualTaggedLastReflectionToZeroEquiv n).trans (gramActualTaggedLastRootEquiv n).symm

theorem gramActualTaggedLastSideReflection_side (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicTaggedCorePort_original ((gramActualTaggedLastSideReflection n X).2.val)).2=
      Fin.rev (gramIntrinsicTaggedCorePort_original X.2.val).2 :=
  (gramActualTaggedLastRootEquiv_symm_side n
    (gramActualTaggedLastReflectionToZeroEquiv n X)).trans
      (gramActualTaggedLastReflectionToZeroEquiv_side n X)

@[simp] theorem gramActualTaggedLastSideReflection_raw (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramMinimalConfigurationRaw (gramActualTaggedLastSideReflection n X).1=
      gramRawPairingReindex (gramRawPairingReflect (gramMinimalConfigurationRaw X.1))
        (finCycle (Fin.last n)).symm := rfl

/-- The literal inverse decoder recovers all original raw mates. -/
theorem gramActualTaggedLastSideReflection_raw_recover (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramRawPairingReflect (gramRawPairingReindex
      (gramMinimalConfigurationRaw (gramActualTaggedLastSideReflection n X).1)
      (finCycle (Fin.last n)))=gramMinimalConfigurationRaw X.1 := by
  rw [gramActualTaggedLastSideReflection_raw]
  have h := gramRawPairingReindex_symm
    (gramRawPairingReflect (gramMinimalConfigurationRaw X.1)) (finCycle (Fin.last n)).symm
  simp only [Equiv.symm_symm] at h
  rw [h,gramRawPairingReflect_twice]

theorem gramActualTaggedLastSideReflection_dirty (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramActualTaggedLastSideReflection n X).1.1 ↔
      Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  let e := finCycle (Fin.last n)
  have he0 : e (0 : Fin (n+1))=Fin.last n := by simp only [e,finCycle_apply,zero_add]
  have hl : e.symm (Fin.last n)=0 := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact he0.symm
  change Fin.last n∈gramIntrinsicDirtyOriginalEdges (X.1.1.reflected.cyclicReindex e.symm) ↔ _
  rw [gramIntrinsicDirtyOriginalEdges_cyclic_mem X.1.1.reflected e.symm
    (gramReindex_symm_next e (finCycle_nextIndex (Fin.last n))),hl,
    gramIntrinsicDirtyOriginalEdges_reflected_mem,Fin.rev_zero]

@[simp] theorem gramActualTaggedLastSideReflection_weight (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) (d m : ℕ) :
    gramMinimalColorWeight (gramActualTaggedLastSideReflection n X).1 d m=
      gramMinimalColorWeight X.1 d m := by
  change gramMinimalColorWeight
    (gramMinimalConfigurationReindex (gramMinimalConfigurationReflect X.1)
      (finCycle (Fin.last n)).symm
      (gramReindex_symm_next _ (finCycle_nextIndex (Fin.last n)))) d m=_
  rw [gramMinimalColorWeight_reindex,gramMinimalColorWeight_reflect]

@[simp] theorem gramActualTaggedLastSideReflection_deficit (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramDimensionDeficit (gramActualTaggedLastSideReflection n X).1.1=
      gramDimensionDeficit X.1.1 := by
  change gramDimensionDeficit (X.1.1.reflected.cyclicReindex (finCycle (Fin.last n)).symm)=_
  rw [gramDimensionDeficit_cyclicReindex,gramDimensionDeficit_reflected]

abbrev GramActualDirtyLastRootSide (n : ℕ) (u : Fin 2) :=
  {X : GramActualTaggedLastRootConfiguration n //
    Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 ∧
      (gramIntrinsicTaggedCorePort_original X.2.val).2=u}

noncomputable def gramActualDirtyLastSourceTargetEquiv (n : ℕ) :
    GramActualDirtyLastRootSide n 0 ≃ GramActualDirtyLastRootSide n 1 :=
  (gramActualTaggedLastSideReflection n).subtypeEquiv (fun X => by
    change (Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1 ∧
      (gramIntrinsicTaggedCorePort_original X.2.val).2=0) ↔ _
    rw [gramActualTaggedLastSideReflection_dirty,gramActualTaggedLastSideReflection_side]
    apply and_congr Iff.rfl
    have h (u : Fin 2) : u=0 ↔ Fin.rev u=1 := by fin_cases u <;> decide
    exact h _)

end EllipsoidFitting.Graph.CompressedLiftGram

end
