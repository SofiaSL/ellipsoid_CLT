import graph.offdiag.gram.dirty.last_state_segments
import graph.offdiag.gram.actual.labeled_strip_family
import graph.offdiag.gram.numeric.strip_state

/-!
# Short terminal equiv

This module collects the following parts, each in its own section:

- `side_reflection_tags`: All actual tags and components under fixed last-side reflection
- `side_reflection_inverse_tags`: Inverse all-tag and true-segment reflection transport
- `short_terminal_equiv`: The exact scalar presentation of genuine short last-rooted terminals
-/

/-! ## `side_reflection_tags` -/

section

/-! # All actual tags and components under fixed last-side reflection

Literal reflection followed by the computed zero-to-last cyclic map
transports every genuine attachment tag. The distinguished tag agrees
with the actual state equivalence, while all physical lengths and
component kinds are determined by the original graph.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
local notation "p" => Sigma.fst (Sigma.fst X)
local notation "W" => Subtype.val (Sigma.snd (Sigma.fst X))
local notation "r" => Equiv.symm (finCycle (Fin.last n))
local notation "he" => gramReindex_symm_next (finCycle (Fin.last n)) (finCycle_nextIndex (Fin.last n))
local notation "R" => gramIntrinsicTaggedCorePortReflectionEquiv p W
local notation "C" => gramIntrinsicTaggedCorePortCyclicEquiv (GramWickPattern.reflected p)
  (gramPatternPairingReflect W) r he
local notation "RS" => gramIntrinsicCoreSegmentReflectionEquiv p
local notation "CS" => gramIntrinsicCoreSegmentCyclicEquiv (GramWickPattern.reflected p) r he
local notation "Y" => gramActualTaggedLastSideReflection n X

noncomputable def gramActualTaggedLastSideReflectionTags :
    GramIntrinsicTaggedCorePort X.1.1≃GramIntrinsicTaggedCorePort (Y).1.1 :=
  (R).symm.trans (C).symm

theorem gramActualTaggedLastSideReflectionTags_original (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePort_original (gramActualTaggedLastSideReflectionTags X z)=
      (gramSampleEndpointCyclicEquiv r).symm
        (gramSampleEndpointReflection (n+1) (gramIntrinsicTaggedCorePort_original z)) := by
  apply (gramSampleEndpointCyclicEquiv r).injective
  have h := gramIntrinsicTaggedCorePortCyclicEquiv_original (p).reflected
    (gramPatternPairingReflect W) r he ((C).symm ((R).symm z))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans ((gramIntrinsicTaggedCorePortReflectionEquiv_symm_original p W z).trans
    ((gramSampleEndpointCyclicEquiv r).apply_symm_apply _).symm)

theorem gramActualTaggedLastSideReflectionTags_side (z : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramActualTaggedLastSideReflectionTags X z)).2=
      Fin.rev (gramIntrinsicTaggedCorePort_original z).2 :=
  (gramIntrinsicTaggedCorePortCyclicEquiv_symm_side (p).reflected
    (gramPatternPairingReflect W) r he ((R).symm z)).trans
      (congrArg Prod.snd (gramIntrinsicTaggedCorePortReflectionEquiv_symm_original p W z))

theorem gramActualTaggedLastSideReflectionTags_kind (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramActualTaggedLastSideReflectionTags X z)=
      gramIntrinsicTaggedCorePortKind z :=
  (gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind (p).reflected
    (gramPatternPairingReflect W) r he ((R).symm z)).trans
      (gramIntrinsicTaggedCorePortReflectionEquiv_symm_kind p W z)

theorem gramActualTaggedLastSideReflectionTags_root :
    gramActualTaggedLastSideReflectionTags X X.2.val=(Y).2.val := by
  apply gramIntrinsicTaggedCorePort_ext_original_kind
  · apply Prod.ext
    · have h := congrArg Prod.fst (gramActualTaggedLastSideReflectionTags_original X X.2.val)
      change (gramIntrinsicTaggedCorePort_original
        (gramActualTaggedLastSideReflectionTags X X.2.val)).1=
          finCycle (Fin.last n) (Fin.rev (gramIntrinsicTaggedCorePort_original X.2.val).1) at h
      rw [X.2.property,Fin.rev_last] at h
      have hlast : finCycle (Fin.last n) (0 : Fin (n+1))=Fin.last n := by
        simp only [finCycle_apply,zero_add]
      exact h.trans (hlast.trans (Y).2.property.symm)
    · exact (gramActualTaggedLastSideReflectionTags_side X X.2.val).trans
        (gramActualTaggedLastSideReflection_side n X).symm
  · exact (gramActualTaggedLastSideReflectionTags_kind X X.2.val).trans
      (gramActualTaggedLastSideReflection_kind n X).symm

theorem gramActualTaggedLastSideReflectionTags_dirty_iff (z : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramActualTaggedLastSideReflectionTags X z)).1∈
        gramIntrinsicDirtyOriginalEdges (Y).1.1 ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  have hc := gramIntrinsicTaggedCorePort_dirty_cyclic_iff (p).reflected
    (gramPatternPairingReflect W) r he ((C).symm ((R).symm z))
  rw [Equiv.apply_symm_apply] at hc
  have hr := gramIntrinsicTaggedCorePort_reflected_dirty_iff p W ((R).symm z)
  rw [Equiv.apply_symm_apply] at hr
  exact hc.symm.trans hr.symm

noncomputable def gramActualTaggedLastSideReflectionSegments :
    GramIntrinsicCoreSegmentClass X.1.1≃GramIntrinsicCoreSegmentClass (Y).1.1 :=
  (RS).symm.trans (CS).symm

theorem gramActualTaggedLastSideReflectionTags_segment (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortSegment (Y).1.1 (gramActualTaggedLastSideReflectionTags X z)=
      gramActualTaggedLastSideReflectionSegments X (gramIntrinsicTaggedCorePortSegment X.1.1 z) := by
  apply (CS).injective
  have hc := gramIntrinsicTaggedCorePort_segment_cyclic (p).reflected r he
    (gramPatternPairingReflect W) ((C).symm ((R).symm z))
  rw [Equiv.apply_symm_apply] at hc
  have hr := gramIntrinsicTaggedCorePort_segment_reflected p W ((R).symm z)
  rw [Equiv.apply_symm_apply] at hr
  change CS (gramIntrinsicTaggedCorePortSegment (Y).1.1 ((C).symm ((R).symm z)))=
    CS ((CS).symm ((RS).symm (gramIntrinsicTaggedCorePortSegment X.1.1 z)))
  rw [Equiv.apply_symm_apply]
  have hr' : gramIntrinsicTaggedCorePortSegment (p).reflected ((R).symm z)=
      (RS).symm (gramIntrinsicTaggedCorePortSegment X.1.1 z) := by
    apply (RS).injective
    rw [Equiv.apply_symm_apply]
    exact hr.symm
  exact hc.symm.trans hr'

theorem gramActualTaggedLastSideReflectionSegments_card (S : GramIntrinsicCoreSegmentClass X.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (Y).1.1 (gramActualTaggedLastSideReflectionSegments X S))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 S) := by
  have hc := gramIntrinsicSegmentPhysicalEdge_card_cyclic (p).reflected r he
    (gramActualTaggedLastSideReflectionSegments X S)
  have heq : CS (gramActualTaggedLastSideReflectionSegments X S)=(RS).symm S :=
    (CS).apply_symm_apply ((RS).symm S)
  rw [heq] at hc
  have hr := gramIntrinsicSegmentPhysicalEdge_card_reflected p ((RS).symm S)
  rw [Equiv.apply_symm_apply] at hr
  exact hc.trans hr

theorem gramActualTaggedLastSideReflectionSegments_stripLength (S : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentStripLength (Y).1.1 (gramActualTaggedLastSideReflectionSegments X S)=
      gramIntrinsicSegmentStripLength X.1.1 S := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact gramActualTaggedLastSideReflectionSegments_card X S

theorem gramActualTaggedLastSideReflectionSegments_dirty_iff (S : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentIsDirty (Y).1.1 (Y).1.2.val (gramActualTaggedLastSideReflectionSegments X S) ↔
      gramIntrinsicSegmentIsDirty X.1.1 X.1.2.val S := by
  have hA : (gramIntrinsicCoreAttachments X.1.1).Nonempty :=
    ⟨X.2.val.1.val,X.2.val.1.property⟩
  exact gramIntrinsicSegmentKind_transport_of_tagged X.1.1 (Y).1.1 X.1.2.val (Y).1.2.val
    (by omega) hA (gramActualTaggedLastSideReflectionTags X)
    (gramActualTaggedLastSideReflectionSegments X)
    (fun z=>gramActualTaggedLastSideReflectionTags_segment X z)
    (fun z=>gramActualTaggedLastSideReflectionTags_dirty_iff X z) S

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `side_reflection_inverse_tags` -/

section

/-! # Inverse all-tag and true-segment reflection transport

The inverse is computed from the forward genuine equivalence and its
actual state roundtrip. Equality casts carry the generated pattern and
all duplicate attachment tags. Physical lengths and component kind are
preserved in the inverse direction as well.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem dirtyReflection_stateEq_root {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y) :
    GramSafePatternEq.taggedPortEquiv
      (congrArg (fun Z : GramActualTaggedLastRootConfiguration n=>Z.1.1) h) X.2.val=Y.2.val := by
  cases h
  rfl

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
local notation "Y" => Equiv.symm (gramActualTaggedLastSideReflection n) X
local notation "h" => congrArg
  (fun Z : GramActualTaggedLastRootConfiguration n=>Sigma.fst (Sigma.fst Z))
  (Equiv.apply_symm_apply (gramActualTaggedLastSideReflection n) X)
local notation "T" => gramActualTaggedLastSideReflectionTags Y
local notation "E" => gramActualTaggedLastSideReflectionSegments Y

noncomputable def gramActualTaggedLastSideReflectionInverseTags :
    GramIntrinsicTaggedCorePort X.1.1≃GramIntrinsicTaggedCorePort (Y).1.1 :=
  (GramSafePatternEq.taggedPortEquiv (h).symm).trans (T).symm

theorem gramActualTaggedLastSideReflectionInverseTags_root :
    gramActualTaggedLastSideReflectionInverseTags X X.2.val=(Y).2.val := by
  apply (T).injective
  change T ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm X.2.val))=T (Y).2.val
  rw [(T).apply_symm_apply (GramSafePatternEq.taggedPortEquiv (h).symm X.2.val)]
  have hr := dirtyReflection_stateEq_root X (gramActualTaggedLastSideReflection n Y)
    ((gramActualTaggedLastSideReflection n).apply_symm_apply X).symm
  exact hr.trans (gramActualTaggedLastSideReflectionTags_root Y).symm

theorem gramActualTaggedLastSideReflectionInverseTags_side (z : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramActualTaggedLastSideReflectionInverseTags X z)).2=
      Fin.rev (gramIntrinsicTaggedCorePort_original z).2 := by
  have hf := gramActualTaggedLastSideReflectionTags_side Y
    ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm z))
  rw [(T).apply_symm_apply (GramSafePatternEq.taggedPortEquiv (h).symm z)] at hf
  have hr := congrArg (Fin.rev : Fin 2→ Fin 2) hf
  simp only [Fin.rev_rev] at hr
  exact hr.symm.trans (congrArg (Fin.rev : Fin 2→ Fin 2)
    (congrArg Prod.snd (GramSafePatternEq.taggedPortEquiv_original (h).symm z)))

theorem gramActualTaggedLastSideReflectionInverseTags_kind (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramActualTaggedLastSideReflectionInverseTags X z)=
      gramIntrinsicTaggedCorePortKind z := by
  have hf := gramActualTaggedLastSideReflectionTags_kind Y
    ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm z))
  rw [(T).apply_symm_apply (GramSafePatternEq.taggedPortEquiv (h).symm z)] at hf
  exact hf.symm.trans (gramSafePatternEq_taggedPort_kind (h).symm z)

theorem gramActualTaggedLastSideReflectionInverseTags_dirty_iff (z : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramActualTaggedLastSideReflectionInverseTags X z)).1∈
        gramIntrinsicDirtyOriginalEdges (Y).1.1 ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  have hf := gramActualTaggedLastSideReflectionTags_dirty_iff Y
    ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm z))
  rw [(T).apply_symm_apply (GramSafePatternEq.taggedPortEquiv (h).symm z)] at hf
  exact hf.symm.trans (GramDirtyPatternEq.tagged_dirty_iff (h).symm z)

noncomputable def gramActualTaggedLastSideReflectionInverseSegments :
    GramIntrinsicCoreSegmentClass X.1.1≃GramIntrinsicCoreSegmentClass (Y).1.1 :=
  (GramDirtyPatternEq.segmentEquiv (h).symm).trans (E).symm

theorem gramActualTaggedLastSideReflectionInverseTags_segment (z : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortSegment (Y).1.1 (gramActualTaggedLastSideReflectionInverseTags X z)=
      gramActualTaggedLastSideReflectionInverseSegments X (gramIntrinsicTaggedCorePortSegment X.1.1 z) := by
  apply (E).injective
  have ht := gramActualTaggedLastSideReflectionTags_segment Y
    ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm z))
  rw [(T).apply_symm_apply (GramSafePatternEq.taggedPortEquiv (h).symm z)] at ht
  change E (gramIntrinsicTaggedCorePortSegment (Y).1.1
      ((T).symm (GramSafePatternEq.taggedPortEquiv (h).symm z)))=
    E ((E).symm (GramDirtyPatternEq.segmentEquiv (h).symm (gramIntrinsicTaggedCorePortSegment X.1.1 z)))
  rw [(E).apply_symm_apply (GramDirtyPatternEq.segmentEquiv (h).symm
    (gramIntrinsicTaggedCorePortSegment X.1.1 z))]
  exact ht.symm.trans (GramDirtyPatternEq.segmentEquiv_tag (h).symm z).symm

theorem gramActualTaggedLastSideReflectionInverseSegments_card (S : GramIntrinsicCoreSegmentClass X.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (Y).1.1
        (gramActualTaggedLastSideReflectionInverseSegments X S))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 S) := by
  have hf := gramActualTaggedLastSideReflectionSegments_card Y
    ((E).symm (GramDirtyPatternEq.segmentEquiv (h).symm S))
  rw [(E).apply_symm_apply (GramDirtyPatternEq.segmentEquiv (h).symm S)] at hf
  exact hf.symm.trans (GramDirtyPatternEq.segmentPhysicalEdge_card (h).symm S)

theorem gramActualTaggedLastSideReflectionInverseSegments_stripLength
    (S : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentStripLength (Y).1.1 (gramActualTaggedLastSideReflectionInverseSegments X S)=
      gramIntrinsicSegmentStripLength X.1.1 S := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode]
  exact gramActualTaggedLastSideReflectionInverseSegments_card X S

theorem gramActualTaggedLastSideReflectionInverseSegments_dirty_iff
    (S : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentIsDirty (Y).1.1 (Y).1.2.val
        (gramActualTaggedLastSideReflectionInverseSegments X S) ↔
      gramIntrinsicSegmentIsDirty X.1.1 X.1.2.val S := by
  have hA : (gramIntrinsicCoreAttachments X.1.1).Nonempty :=
    ⟨X.2.val.1.val,X.2.val.1.property⟩
  exact gramIntrinsicSegmentKind_transport_of_tagged X.1.1 (Y).1.1 X.1.2.val (Y).1.2.val
    (by omega) hA (gramActualTaggedLastSideReflectionInverseTags X)
    (gramActualTaggedLastSideReflectionInverseSegments X)
    (fun z=>gramActualTaggedLastSideReflectionInverseTags_segment X z)
    (fun z=>gramActualTaggedLastSideReflectionInverseTags_dirty_iff X z) S

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `short_terminal_equiv` -/

section

/-! # The exact scalar presentation of genuine short last-rooted terminals

A variable positive-length proper last-rooted original word whose true
physical segments are short is exactly the bounded genuine short scheme
with its original last-rooted attachment tag. The numeric length bound
is derived from the physical occurrence ledger.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

def GramActualLastShortProperty (δ n : ℕ) (X : GramActualTaggedLastRootConfiguration n) : Prop:=
  (∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) ∧
    (gramDimensionDeficit X.1.1).toNat=δ ∧
      ∀C : GramIntrinsicCoreSegmentClass X.1.1,Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)≤4

abbrev GramActualLastShortTerminal (δ : ℕ):=
  Σn : ℕ,{X : GramActualTaggedLastRootConfiguration n // GramActualLastShortProperty δ n X}

abbrev GramActualLastTaggedShortCoreScheme (δ : ℕ):=
  {S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val}

noncomputable def gramActualLastShortTerminalToScheme {δ : ℕ}
    (X : GramActualLastShortTerminal δ) : GramActualLastTaggedShortCoreScheme δ:=by
  let Y:=X.2.val
  let core:GramActualShortCoreScheme δ:=gramActualShortCoreSchemeOf δ Y.1
    ⟨by omega,X.2.property.1,⟨Y.2.val.1.val,Y.2.val.1.property⟩,
      X.2.property.2.1,X.2.property.2.2⟩
  refine ⟨⟨core,Y.2.val⟩,?_⟩
  change (gramIntrinsicTaggedCorePort_original Y.2.val).1.val+1=X.1+1
  exact congrArg (fun i : Fin (X.1+1)=>i.val+1) Y.2.property

noncomputable def gramActualLastShortTerminalOfScheme {δ : ℕ}
    (S : GramActualLastTaggedShortCoreScheme δ) : GramActualLastShortTerminal δ:=by
  rcases S with ⟨⟨⟨⟨q,hq⟩,⟨A,hA⟩⟩,z⟩,hz⟩
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hA.1)
  | succ n=>
    have hlast:(gramIntrinsicTaggedCorePort_original z).1=Fin.last n:=by
      apply Fin.ext
      change (gramIntrinsicTaggedCorePort_original z).1.val=n
      change (gramIntrinsicTaggedCorePort_original z).1.val+1=n+1 at hz
      omega
    exact ⟨n,⟨⟨A,⟨z,hlast⟩⟩,hA.2.1,hA.2.2.2.1,hA.2.2.2.2⟩⟩

noncomputable def gramActualLastShortTerminalEquiv (δ : ℕ) :
    GramActualLastShortTerminal δ ≃ GramActualLastTaggedShortCoreScheme δ where
  toFun:=gramActualLastShortTerminalToScheme
  invFun:=gramActualLastShortTerminalOfScheme
  left_inv:=by
    rintro ⟨n,⟨⟨A,⟨z,hz⟩⟩,hf,hd,hs⟩⟩
    rfl
  right_inv:=by
    rintro ⟨⟨⟨⟨q,hq⟩,⟨A,hA⟩⟩,z⟩,hz⟩
    cases q with
    | zero=>exact False.elim (Nat.not_lt_zero _ hA.1)
    | succ n=>rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end
