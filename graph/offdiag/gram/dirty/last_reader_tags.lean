import graph.offdiag.gram.dirty.last
import graph.offdiag.gram.tagged.last_state_ext
import graph.offdiag.gram.dirty.target_old_root
import graph.offdiag.gram.intrinsic.cyclic_segment_metadata

/-!
# Last reader tags

This module collects the following parts, each in its own section:

- `last_state_roundtrip`: Actual side and attachment kind under a dirty reader
- `last_reader_injective`: Joint recovery of actual independent dirty strip records
- `last_reader_tags`: Every actual tag and physical segment of the dirty reader
-/

/-! ## `last_state_roundtrip` -/

section

/-! # Actual side and attachment kind under a dirty reader -/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramFreshDirtyTaggedEndpoint_side {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (u : GramIntrinsicCoreVertex (gramMinimalPattern W)) (x : GramSampleEndpoint (n+1)) :
    (gramFreshDirtyTaggedEndpoint p W hd u x).2=x.2 := by
  by_cases h : u.val=Sum.inr (gramFreshOldDirtyBlock p W hd) ∧ x=(Fin.last n,1)
  · rw [h.2,gramFreshDirtyTaggedEndpoint_block p W hd u h.1]
  · simp only [gramFreshDirtyTaggedEndpoint,ite_eq_right h,gramFreshOldEndpoint_side]

section
variable {n : ℕ} (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
  (π : Equiv.Perm (Fin 2))
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
  (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
    Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
  (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))

theorem gramFreshDirtyTaggedCorePortEquiv_side :
    (gramIntrinsicTaggedCorePort_original
      (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z)).2=
        (gramIntrinsicTaggedCorePort_original z).2 := by
  rw [gramFreshDirtyTaggedCorePortEquiv_original]
  exact gramFreshDirtyTaggedEndpoint_side p W hd z.1.val _

theorem gramFreshDirtyTaggedCorePortEquiv_kind :
    gramIntrinsicTaggedCorePortKind (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z)=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicDamagedVertexKind
    (gramFreshDamagedVertexMap p W π (gramIntrinsicTaggedCorePort_attachment z).val)=
      gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val
  cases (gramIntrinsicTaggedCorePort_attachment z).val <;> rfl

theorem gramCanonicalDirtyLastReader_side
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalDirtyLastReader p W z hd hne π hzlast).2.val).2=
        (gramIntrinsicTaggedCorePort_original z).2 := by
  change (gramIntrinsicTaggedCorePort_original
    ((gramIntrinsicTaggedCorePortCyclicEquiv (gramFreshInsertedPattern p W π)
      (gramFreshInsertedPairing p W π) _
      (gramSingletonRotation_next _)).symm
        (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z))).2=_
  exact (gramIntrinsicTaggedCorePortCyclicEquiv_symm_side _ _ _ _ _).trans
    (gramFreshDirtyTaggedCorePortEquiv_side p W π hd hne z)

theorem gramCanonicalDirtyLastReader_kind
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    gramIntrinsicTaggedCorePortKind
      (gramCanonicalDirtyLastReader p W z hd hne π hzlast).2.val=
        gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicTaggedCorePortKind
    ((gramIntrinsicTaggedCorePortCyclicEquiv (gramFreshInsertedPattern p W π)
      (gramFreshInsertedPairing p W π) _
      (gramSingletonRotation_next _)).symm
        (gramFreshDirtyTaggedCorePortEquiv p W π hd hne z))=_
  exact (gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind _ _ _ _ _).trans
    (gramFreshDirtyTaggedCorePortEquiv_kind p W π hd hne z)

end

section ActualTarget
variable {n : ℕ} (A : GramMinimalConfiguration (n+2))
  (hfull : ∀v : GramIntrinsicDamagedVertex A.1,GramIntrinsicBridgeCore A.1 v)
  (z : GramIntrinsicTaggedCorePort A.1)
  (hd : (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges A.1)
  (hlong : 4 < Nat.card (GramIntrinsicSegmentPhysicalEdge A.1
    (gramIntrinsicCoreBoundarySegmentProjection A.1 (gramIntrinsicTaggedCorePortBoundary A.1 z))))
  (ht : (gramIntrinsicTaggedCorePort_original z).2=1)
local notation "Q" => gramMarkedDirtyBoundaryErased A hfull z hd hlong
local notation "zold" => gramMarkedDirtyBoundaryErasedRootTag A hfull z hd hlong
local notation "π" => gramMarkedDirtyBoundaryOrientation A hfull z hd hlong
local notation "hdQ" => gramMarkedDirtyBoundaryErased_dirty A hfull z hd hlong
include A hfull z hd hlong

theorem gramMarkedDirtyBoundaryErased_samples_ne :
    Quotient.mk (Q).1.sample (Fin.last n)≠Quotient.mk (Q).1.sample (0 : Fin (n+1)) := by
  intro h
  apply gramMarkedDirtyBoundaryErased_nonloop A hfull z hd hlong
  have hh := Quotient.exact h
  simpa only [nextIndex_last] using hh

include ht

/-- The actual inverse target root is sample-tagged. An alternate block
tag would have the wrong literal inserted target edge. -/
theorem gramMarkedDirtyTargetErasedRoot_kind :
    gramIntrinsicTaggedCorePortKind zold=false := by
  have hx := gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht
  have hm := (gramIntrinsicCoreAttachmentPortsAt_mem_iff (Q).1
    (gramIntrinsicTaggedCorePort_attachment zold)
    (gramIntrinsicTaggedCorePort_original zold)).mp (zold).2.property
  rw [hx] at hm
  rcases hm.2.2 with hs|hb
  · change gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment zold).val=false
    rw [hs]
    rfl
  · have hblock : gramIntrinsicDamagedBlockOfEdge (Q).1 (Fin.last n)=
        gramFreshOldDirtyBlock (Q).1 (Q).2.val hdQ :=
      gramIntrinsicDamagedBlock_mem_unique (Q).1 (Q).2.val _ _ _
        (gramIntrinsicDamagedBlockOfEdge_mem (Q).1 _) (Finset.mem_singleton_self _)
    rw [hblock] at hb
    have hp := gramMarkedDirtyTargetErasedRoot_forwardEndpoint A hfull z hd hlong ht
    rw [hx,gramFreshDirtyTaggedEndpoint_block (Q).1 (Q).2.val hdQ (zold).1.val hb] at hp
    exact False.elim (Fin.castSucc_ne_last (Fin.last n) (congrArg Prod.fst hp))

/-- The whole actual last-rooted state, including its original attachment
tag, is reconstructed from the proper old state and the Fin2 orientation. -/
theorem gramMarkedDirtyTarget_last_state_roundtrip
    (hzlast : (gramIntrinsicTaggedCorePort_original z).1=Fin.last (n+1)) :
    gramCanonicalDirtyLastReader (Q).1 (Q).2.val zold hdQ
      (gramMarkedDirtyBoundaryErased_samples_ne A hfull z hd hlong) π
      (congrArg Prod.fst (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht))=
        (⟨A,⟨z,hzlast⟩⟩ : GramActualTaggedLastRootConfiguration (n+1)) := by
  apply gramActualTaggedLastRootConfiguration_ext
  · change gramMinimalConfigurationRaw
      (gramCanonicalDirtyLastReader (Q).1 (Q).2.val zold hdQ
        (gramMarkedDirtyBoundaryErased_samples_ne A hfull z hd hlong) π
        (congrArg Prod.fst (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht))).1=
      gramMinimalConfigurationRaw A
    exact (gramCanonicalDirtyLastReader_raw (Q).1 (Q).2.val zold hdQ
      (gramMarkedDirtyBoundaryErased_samples_ne A hfull z hd hlong) π
      (congrArg Prod.fst (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht))).trans
        (gramMarkedDirtyTarget_last_raw_roundtrip A hfull z hd hlong ht hzlast).symm
  · exact (gramCanonicalDirtyLastReader_side (Q).1 (Q).2.val π hdQ
      (gramMarkedDirtyBoundaryErased_samples_ne A hfull z hd hlong) zold
      (congrArg Prod.fst (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht))).trans
        ((congrArg Prod.snd (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht)).trans ht.symm)
  · have hroot : gramIntrinsicTaggedCorePortKind z=false := by
      change gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val=false
      rw [gramMarkedDirtyBoundary_root_sample A.1 A.2.val (by omega) hfull z hd hlong]
      rfl
    exact (gramCanonicalDirtyLastReader_kind (Q).1 (Q).2.val π hdQ
      (gramMarkedDirtyBoundaryErased_samples_ne A hfull z hd hlong) zold
      (congrArg Prod.fst (gramMarkedDirtyTargetErasedRoot_original A hfull z hd hlong ht))).trans
        ((gramMarkedDirtyTargetErasedRoot_kind A hfull z hd hlong ht).trans hroot.symm)

end ActualTarget
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_injective` -/

section

/-! # Joint recovery of actual independent dirty strip records

The last-root endpoint and its true S/B attachment kind determine the
reader's cyclic normalization. Equal actual outputs therefore have the
same normalization. The literal fresh-mate restriction recovers both
Fin2 orientation and the entire proper old word; actual last-state
extensionality recovers its original tag. No layout or kernel premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- At literal old-last the output root edge is determined by actual
endpoint side and attachment kind, with no independent selector. -/
theorem gramFreshDirtyTaggedEndpoint_last_root_edge {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    (gramFreshDirtyTaggedEndpoint p W hd z.1.val (gramIntrinsicTaggedCorePort_original z)).1=
      if (gramIntrinsicTaggedCorePort_original z).2=0 then (Fin.last n).castSucc
      else if gramIntrinsicTaggedCorePortKind z=true then (Fin.last n).castSucc else Fin.last (n+1) := by
  by_cases hs : (gramIntrinsicTaggedCorePort_original z).2=0
  · have hx : gramIntrinsicTaggedCorePort_original z=(Fin.last n,0) := Prod.ext hz hs
    rw [hx,gramFreshDirtyTaggedEndpoint_other p W hd z.1.val _ (by
      intro h
      exact zero_ne_one (congrArg Prod.snd h)),gramFreshOldEndpoint_source]
    simp
  · have ht : (gramIntrinsicTaggedCorePort_original z).2=1 := by
      apply Fin.ext
      have hi := (gramIntrinsicTaggedCorePort_original z).2.isLt
      have hn : (gramIntrinsicTaggedCorePort_original z).2.val≠0 := fun h=>hs (Fin.ext h)
      omega
    have hx : gramIntrinsicTaggedCorePort_original z=(Fin.last n,1) := Prod.ext hz ht
    have hm := (gramIntrinsicCoreAttachmentPortsAt_mem_iff (gramMinimalPattern W)
      (gramIntrinsicTaggedCorePort_attachment z) (gramIntrinsicTaggedCorePort_original z)).mp z.2.property
    rw [hx] at hm
    have hblock : gramIntrinsicDamagedBlockOfEdge (gramMinimalPattern W) (Fin.last n)=
        gramFreshOldDirtyBlock p W hd :=
      gramIntrinsicDamagedBlock_mem_unique (gramMinimalPattern W) (gramMinimalPairing W) _ _ _
        (gramIntrinsicDamagedBlockOfEdge_mem (gramMinimalPattern W) _) (Finset.mem_singleton_self _)
    rw [hblock] at hm
    rcases hm.2.2 with hS|hB
    · have hk : gramIntrinsicTaggedCorePortKind z=false := by
        change gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val=false
        rw [hS]
        rfl
      have hn : z.1.val.val≠Sum.inr (gramFreshOldDirtyBlock p W hd) := by
        intro h
        cases hS.symm.trans h
      rw [gramFreshDirtyTaggedEndpoint_not_block p W hd z.1.val hn,hx,
        gramFreshOldEndpoint_target_last]
      simp [hk]
    · have hk : gramIntrinsicTaggedCorePortKind z=true := by
        change gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val=true
        rw [hB]
        rfl
      rw [hx,gramFreshDirtyTaggedEndpoint_block p W hd z.1.val hB]
      simp [hk]

/-- Canonical actual proper old state: its generated pattern is retained
as part of the true minimal configuration, not supplied as an oracle. -/
noncomputable def gramDirtyReaderOldLastState {n : ℕ} (p : GramWickPattern (n+1))
    (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n) :
    GramActualTaggedLastRootConfiguration n :=
  ⟨⟨gramMinimalPattern W,gramMinimalPairing W,rfl⟩,⟨z,hz⟩⟩

private theorem dirtyReader_raw_reindex_cancel {k : ℕ} (P Q : GramRawPairing k)
    (e : Equiv.Perm (Fin k)) (h : gramRawPairingReindex P e=gramRawPairingReindex Q e) : P=Q := by
  calc
    P=gramRawPairingReindex (gramRawPairingReindex P e) e.symm :=
      (gramRawPairingReindex_symm P e).symm
    _=gramRawPairingReindex (gramRawPairingReindex Q e) e.symm := congrArg (fun R=>gramRawPairingReindex R e.symm) h
    _=Q := gramRawPairingReindex_symm Q e

/-- The whole actual output recovers orientation and the complete proper
old last-tagged state, even when the two old patterns differ. -/
theorem gramCanonicalDirtyLastReader_joint_injective {n : ℕ}
    (p q : GramWickPattern (n+1)) (W : GramPatternPairing p) (V : GramPatternPairing q)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (w : GramIntrinsicTaggedCorePort (gramMinimalPattern V))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (he : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern V))
    (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (hne' : Quotient.mk (gramMinimalPattern V).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern V).sample (0 : Fin (n+1)))
    (σ τ : Equiv.Perm (Fin 2))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hw : (gramIntrinsicTaggedCorePort_original w).1=Fin.last n)
    (h : gramCanonicalDirtyLastReader p W z hd hne σ hz=
      gramCanonicalDirtyLastReader q V w he hne' τ hw) :
    σ=τ ∧ gramDirtyReaderOldLastState p W z hz=gramDirtyReaderOldLastState q V w hw := by
  have hsOut := congrArg (fun X : GramActualTaggedLastRootConfiguration (n+1) =>
    (gramIntrinsicTaggedCorePort_original X.2.val).2) h
  have hs : (gramIntrinsicTaggedCorePort_original z).2=(gramIntrinsicTaggedCorePort_original w).2 :=
    (gramCanonicalDirtyLastReader_side p W σ hd hne z hz).symm.trans
      (hsOut.trans (gramCanonicalDirtyLastReader_side q V τ he hne' w hw))
  have hkOut := congrArg (fun X : GramActualTaggedLastRootConfiguration (n+1) =>
    gramIntrinsicTaggedCorePortKind X.2.val) h
  have hk : gramIntrinsicTaggedCorePortKind z=gramIntrinsicTaggedCorePortKind w :=
    (gramCanonicalDirtyLastReader_kind p W σ hd hne z hz).symm.trans
      (hkOut.trans (gramCanonicalDirtyLastReader_kind q V τ he hne' w hw))
  have hr :
      (gramFreshDirtyTaggedEndpoint p W hd z.1.val (gramIntrinsicTaggedCorePort_original z)).1=
        (gramFreshDirtyTaggedEndpoint q V he w.1.val (gramIntrinsicTaggedCorePort_original w)).1 := by
    rw [gramFreshDirtyTaggedEndpoint_last_root_edge p W z hd hz,
      gramFreshDirtyTaggedEndpoint_last_root_edge q V w he hw,hs,hk]
  have hraw := congrArg (fun X : GramActualTaggedLastRootConfiguration (n+1) =>
    gramMinimalConfigurationRaw X.1) h
  change gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader p W z hd hne σ hz).1=
    gramMinimalConfigurationRaw (gramCanonicalDirtyLastReader q V w he hne' τ hw).1 at hraw
  rw [gramCanonicalDirtyLastReader_raw,gramCanonicalDirtyLastReader_raw,hr] at hraw
  have hFresh : gramFreshInsert n σ W.val=gramFreshInsert n τ V.val :=
    dirtyReader_raw_reindex_cancel _ _ _ hraw
  have hrec := @gramFreshInsert_joint_injective n (σ,W.val) (τ,V.val) hFresh
  have hπ : σ=τ := congrArg Prod.fst hrec
  have hW : W.val=V.val := congrArg Prod.snd hrec
  exact ⟨hπ,gramActualTaggedLastRootConfiguration_ext
    (gramDirtyReaderOldLastState p W z hz) (gramDirtyReaderOldLastState q V w hw) hW hs hk⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_reader_tags` -/

section

/-! # Every actual tag and physical segment of the dirty reader

The reader transports all attachment-dependent tags, then applies its
computed cyclic normalization. True segment fibers gain two incidences
on exactly the active component and are unchanged on every other
component. No labels or component-status word are supplied.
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
  (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
local notation "old" => gramMinimalPattern W
local notation "new" => gramFreshInsertedPattern p W π
local notation "U" => gramFreshInsertedPairing p W π
local notation "T" => gramFreshDirtyTaggedCorePortEquiv p W π hd hne
local notation "i" => Prod.fst (gramIntrinsicTaggedCorePort_original (T z))
local notation "r" => gramSingletonRotation i
local notation "E" => gramIntrinsicTaggedCorePortCyclicEquiv new U r (gramSingletonRotation_next i)
local notation "S" => gramIntrinsicCoreSegmentCyclicEquiv new r (gramSingletonRotation_next i)
local notation "F" => gramFreshDirtySegmentEquiv p W π hd hne
local notation "X" => gramCanonicalDirtyLastReader p W z hd hne π hz

noncomputable def gramCanonicalDirtyLastReaderTaggedPortEquiv :
    GramIntrinsicTaggedCorePort old≃GramIntrinsicTaggedCorePort (X).1.1 :=
  (T).trans (E).symm

@[simp] theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_root :
    gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz z=(X).2.val := rfl

theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_original
    (w : GramIntrinsicTaggedCorePort old) :
    gramIntrinsicTaggedCorePort_original
      (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz w)=
        (gramSampleEndpointCyclicEquiv r).symm
          (gramFreshDirtyTaggedEndpoint p W hd w.1.val
            (gramIntrinsicTaggedCorePort_original w)) := by
  apply (gramSampleEndpointCyclicEquiv r).injective
  have h := gramIntrinsicTaggedCorePortCyclicEquiv_original new U r
    (gramSingletonRotation_next i) ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans ((gramFreshDirtyTaggedCorePortEquiv_original p W π hd hne w).trans
    ((gramSampleEndpointCyclicEquiv r).apply_symm_apply _).symm)

theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_side
    (w : GramIntrinsicTaggedCorePort old) :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz w)).2=
        (gramIntrinsicTaggedCorePort_original w).2 :=
  (gramIntrinsicTaggedCorePortCyclicEquiv_symm_side new U r
    (gramSingletonRotation_next i) (T w)).trans
      (gramFreshDirtyTaggedCorePortEquiv_side p W π hd hne w)

theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_kind
    (w : GramIntrinsicTaggedCorePort old) :
    gramIntrinsicTaggedCorePortKind
      (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz w)=
        gramIntrinsicTaggedCorePortKind w :=
  (gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind new U r
    (gramSingletonRotation_next i) (T w)).trans
      (gramFreshDirtyTaggedCorePortEquiv_kind p W π hd hne w)

theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_dirty_iff
    (w : GramIntrinsicTaggedCorePort old) :
    (gramIntrinsicTaggedCorePort_original
      (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz w)).1∈
        gramIntrinsicDirtyOriginalEdges (X).1.1 ↔
      (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges old := by
  have h := gramIntrinsicTaggedCorePort_dirty_cyclic_iff new U r
    (gramSingletonRotation_next i) ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (gramFreshDirtyTaggedPort_dirty_iff p W π hd hne w)

noncomputable def gramCanonicalDirtyLastReaderSegmentEquiv :
    GramIntrinsicCoreSegmentClass old≃GramIntrinsicCoreSegmentClass (X).1.1 :=
  (F).trans (S).symm

theorem gramCanonicalDirtyLastReaderTaggedPortEquiv_segment
    (w : GramIntrinsicTaggedCorePort old) :
    gramIntrinsicTaggedCorePortSegment (X).1.1
        (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd hne π hz w)=
      gramCanonicalDirtyLastReaderSegmentEquiv p W z hd hne π hz
        (gramIntrinsicTaggedCorePortSegment old w) := by
  apply (S).injective
  have h := gramIntrinsicTaggedCorePort_segment_cyclic new r
    (gramSingletonRotation_next i) U ((E).symm (T w))
  rw [Equiv.apply_symm_apply] at h
  change S (gramIntrinsicTaggedCorePortSegment (X).1.1 ((E).symm (T w)))=
    S ((S).symm (F (gramIntrinsicTaggedCorePortSegment old w)))
  rw [Equiv.apply_symm_apply]
  exact h.symm.trans (gramFreshDirtyTaggedPort_segment p W π hd hne w)

theorem gramCanonicalDirtyLastReaderSegmentPhysicalEdge_card
    (C : GramIntrinsicCoreSegmentClass old) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (X).1.1
        (gramCanonicalDirtyLastReaderSegmentEquiv p W z hd hne π hz C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge old C)+
        if C=gramIntrinsicTaggedCorePortSegment old z then 2 else 0 := by
  have hcy := gramIntrinsicSegmentPhysicalEdge_card_cyclic new r (gramSingletonRotation_next i)
    (gramCanonicalDirtyLastReaderSegmentEquiv p W z hd hne π hz C)
  have he : S (gramCanonicalDirtyLastReaderSegmentEquiv p W z hd hne π hz C)=F C :=
    (S).apply_symm_apply (F C)
  rw [he] at hcy
  have hf := gramFreshDirtySegmentPhysicalEdge_card p W π hd hne C
  rw [←gramFreshDirtyTaggedPort_root_segment p W z π hd hne hz] at hf
  have hi : (gramIntrinsicCoreBoundarySegmentProjection old
      (gramIntrinsicTaggedCorePortBoundary old z)=C) ↔
      C=gramIntrinsicTaggedCorePortSegment old z := ⟨Eq.symm,Eq.symm⟩
  exact hcy.trans (by simpa only [hi] using hf)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
