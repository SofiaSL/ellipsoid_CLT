import graph.offdiag.gram.dirty.last_reader_tags
import graph.offdiag.gram.dirty.last
import graph.offdiag.gram.last.side_reflection_domain
import graph.offdiag.gram.normalization_mark_maps

/-!
# Last state segments

This module collects the following parts, each in its own section:

- `last_state_reader`: The enabled dirty reader depends on an actual proper lower state
- `last_source_reader`: The independent source-side dirty strip reader
- `last_state_segments`: Actual dirty-state tags and computed segment metadata
-/

/-! ## `last_state_reader` -/

section

/-! # The enabled dirty reader depends on an actual proper lower state

The original minimum computes its generated-root cast. The real active
physical length supplies the nonloop condition. Equal reader outputs
recover the orientation and the complete actual lower state, with no
independent root chart or nonloop symbol.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramDirtyLastStateCanonicalRoot {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    GramIntrinsicTaggedCorePort (gramMinimalPattern X.1.2.val) :=
  GramSafePatternEq.taggedPortEquiv X.1.2.property.symm X.2.val

theorem gramDirtyLastStateCanonicalRoot_original {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePort_original (gramDirtyLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePort_original X.2.val :=
  GramSafePatternEq.taggedPortEquiv_original X.1.2.property.symm X.2.val

theorem gramDirtyLastStateCanonicalRoot_kind {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortKind (gramDirtyLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePortKind X.2.val :=
  gramSafePatternEq_taggedPort_kind X.1.2.property.symm X.2.val

theorem gramDirtyLastStateCanonicalRoot_last {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastStateCanonicalRoot X)).1=Fin.last n :=
  (congrArg Prod.fst (gramDirtyLastStateCanonicalRoot_original X)).trans X.2.property

private theorem dirtyState_patternEq_length {k : ℕ} {p q : GramWickPattern k}
    (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortPhysicalLength q (GramSafePatternEq.taggedPortEquiv h z)=
      gramIntrinsicTaggedCorePortPhysicalLength p z := by
  cases h
  rfl

theorem gramDirtyLastStateCanonicalRoot_length {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortPhysicalLength (gramMinimalPattern X.1.2.val)
        (gramDirtyLastStateCanonicalRoot X)=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val :=
  dirtyState_patternEq_length X.1.2.property.symm X.2.val

theorem gramDirtyLastStateCanonicalRoot_dirty {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1) :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern X.1.2.val) := by
  rw [X.1.2.property]
  exact hd

theorem gramDirtyLastState_nonloop {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val) :
    Quotient.mk (gramMinimalPattern X.1.2.val).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern X.1.2.val).sample (0 : Fin (n+1)) := by
  apply gramIntrinsicDirtyTaggedRoot_nonloop_of_long
    (gramMinimalPattern X.1.2.val) (gramMinimalPairing X.1.2.val)
    (gramDirtyLastStateCanonicalRoot X)
  · rw [gramDirtyLastStateCanonicalRoot_last]
    exact gramDirtyLastStateCanonicalRoot_dirty X hd
  · exact gramDirtyLastStateCanonicalRoot_last X
  · change 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramMinimalPattern X.1.2.val)
      (gramDirtyLastStateCanonicalRoot X)
    rw [gramDirtyLastStateCanonicalRoot_length]
    exact hl

/-- Only the actual lower word, true tag and orientation are read. -/
noncomputable def gramDirtyLastStateReader {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) : GramActualTaggedLastRootConfiguration (n+1) :=
  gramCanonicalDirtyLastReader X.1.1 X.1.2.val (gramDirtyLastStateCanonicalRoot X)
    (gramDirtyLastStateCanonicalRoot_dirty X hd) (gramDirtyLastState_nonloop X hd hl)
    π (gramDirtyLastStateCanonicalRoot_last X)

theorem gramDirtyLastState_canonical_eq {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n) :
    gramDirtyReaderOldLastState X.1.1 X.1.2.val (gramDirtyLastStateCanonicalRoot X)
      (gramDirtyLastStateCanonicalRoot_last X)=X := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact congrArg Prod.snd (gramDirtyLastStateCanonicalRoot_original X)
  · exact gramDirtyLastStateCanonicalRoot_kind X

theorem gramDirtyLastStateReader_side {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastStateReader X hd hl π).2.val).2=
      (gramIntrinsicTaggedCorePort_original X.2.val).2 :=
  (gramCanonicalDirtyLastReader_side X.1.1 X.1.2.val π
    (gramDirtyLastStateCanonicalRoot_dirty X hd) (gramDirtyLastState_nonloop X hd hl)
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_last X)).trans
      (congrArg Prod.snd (gramDirtyLastStateCanonicalRoot_original X))

theorem gramDirtyLastStateReader_kind {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    gramIntrinsicTaggedCorePortKind (gramDirtyLastStateReader X hd hl π).2.val=
      gramIntrinsicTaggedCorePortKind X.2.val :=
  (gramCanonicalDirtyLastReader_kind X.1.1 X.1.2.val π
    (gramDirtyLastStateCanonicalRoot_dirty X hd) (gramDirtyLastState_nonloop X hd hl)
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_last X)).trans
      (gramDirtyLastStateCanonicalRoot_kind X)

theorem gramDirtyLastStateReader_root_length {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    gramIntrinsicTaggedCorePortPhysicalLength (gramDirtyLastStateReader X hd hl π).1.1
        (gramDirtyLastStateReader X hd hl π).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val+2 := by
  have h := gramCanonicalDirtyLastReader_root_length X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) π (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) (gramDirtyLastStateCanonicalRoot_last X)
  change gramIntrinsicTaggedCorePortPhysicalLength (gramDirtyLastStateReader X hd hl π).1.1
    (gramDirtyLastStateReader X hd hl π).2.val=
    gramIntrinsicTaggedCorePortPhysicalLength (gramMinimalPattern X.1.2.val)
      (gramDirtyLastStateCanonicalRoot X)+2 at h
  exact h.trans (congrArg (fun t : ℕ=>t+2) (gramDirtyLastStateCanonicalRoot_length X))

theorem gramDirtyLastStateReader_root_long {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    4 < gramIntrinsicTaggedCorePortPhysicalLength (gramDirtyLastStateReader X hd hl π).1.1
      (gramDirtyLastStateReader X hd hl π).2.val := by
  rw [gramDirtyLastStateReader_root_length]
  omega

theorem gramDirtyLastStateReader_all_core {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2))
    (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) :
    ∀v : GramIntrinsicDamagedVertex (gramDirtyLastStateReader X hd hl π).1.1,
      GramIntrinsicBridgeCore (gramDirtyLastStateReader X hd hl π).1.1 v := by
  have hf : ∀v : GramIntrinsicDamagedVertex (gramMinimalPattern X.1.2.val),
      GramIntrinsicBridgeCore (gramMinimalPattern X.1.2.val) v := by
    rw [X.1.2.property]
    exact hfull
  exact gramCanonicalDirtyLastReader_all_core X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) π (gramDirtyLastStateCanonicalRoot_last X) hf

theorem gramDirtyLastStateReader_deficit {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) :
    gramDimensionDeficit (gramDirtyLastStateReader X hd hl π).1.1=
      gramDimensionDeficit X.1.1 :=
  (gramCanonicalDirtyLastReader_deficit X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) π (gramDirtyLastStateCanonicalRoot_last X)).trans
      (congrArg gramDimensionDeficit X.1.2.property)

theorem gramDirtyLastStateReader_weight {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) (d m : ℕ) :
    gramMinimalColorWeight (gramDirtyLastStateReader X hd hl π).1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight X.1 d m := by
  rw [gramMinimalColorWeight_eq_generated,gramMinimalColorWeight_eq_generated]
  exact gramCanonicalDirtyLastReader_weight X.1.1 X.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot_dirty X hd)
    (gramDirtyLastState_nonloop X hd hl) π (gramDirtyLastStateCanonicalRoot_last X) d m

theorem gramDirtyLastStateReader_congr {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n) (h : X=Y)
    (hdX : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hdY : Fin.last n∈gramIntrinsicDirtyOriginalEdges Y.1.1)
    (hlX : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (hlY : 2 < gramIntrinsicTaggedCorePortPhysicalLength Y.1.1 Y.2.val)
    (π : Equiv.Perm (Fin 2)) :
    gramDirtyLastStateReader X hdX hlX π=gramDirtyLastStateReader Y hdY hlY π := by
  subst Y
  rfl

theorem gramDirtyLastStateReader_joint_injective {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n)
    (hdX : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hdY : Fin.last n∈gramIntrinsicDirtyOriginalEdges Y.1.1)
    (hlX : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (hlY : 2 < gramIntrinsicTaggedCorePortPhysicalLength Y.1.1 Y.2.val)
    (σ τ : Equiv.Perm (Fin 2))
    (h : gramDirtyLastStateReader X hdX hlX σ=gramDirtyLastStateReader Y hdY hlY τ) :
    σ=τ ∧ X=Y := by
  have hr := gramCanonicalDirtyLastReader_joint_injective X.1.1 Y.1.1 X.1.2.val Y.1.2.val
    (gramDirtyLastStateCanonicalRoot X) (gramDirtyLastStateCanonicalRoot Y)
    (gramDirtyLastStateCanonicalRoot_dirty X hdX) (gramDirtyLastStateCanonicalRoot_dirty Y hdY)
    (gramDirtyLastState_nonloop X hdX hlX) (gramDirtyLastState_nonloop Y hdY hlY) σ τ
    (gramDirtyLastStateCanonicalRoot_last X) (gramDirtyLastStateCanonicalRoot_last Y) h
  exact ⟨hr.1,(gramDirtyLastState_canonical_eq X).symm.trans
    (hr.2.trans (gramDirtyLastState_canonical_eq Y))⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_source_reader` -/

section

/-! # The independent source-side dirty strip reader

The source primitive is the conjugate of the real target primitive by
the fixed whole-trace reflection and literal root restoration. Both
directions preserve the genuine enabled domain. Only the orientation
and the actual lower tagged word enter the decoder.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramIntrinsicTaggedCorePortReflectionEquiv_kind {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort p.reflected) :
    gramIntrinsicTaggedCorePortKind (gramIntrinsicTaggedCorePortReflectionEquiv p W z)=
      gramIntrinsicTaggedCorePortKind z := by
  change gramIntrinsicDamagedVertexKind
    (gramIntrinsicDamagedVertexReflectionEquiv p (gramIntrinsicTaggedCorePort_attachment z).val)=
      gramIntrinsicDamagedVertexKind (gramIntrinsicTaggedCorePort_attachment z).val
  cases (gramIntrinsicTaggedCorePort_attachment z).val <;> rfl

theorem gramIntrinsicTaggedCorePortReflectionEquiv_symm_kind {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p) (z : GramIntrinsicTaggedCorePort p) :
    gramIntrinsicTaggedCorePortKind ((gramIntrinsicTaggedCorePortReflectionEquiv p W).symm z)=
      gramIntrinsicTaggedCorePortKind z := by
  have h := gramIntrinsicTaggedCorePortReflectionEquiv_kind p W
    ((gramIntrinsicTaggedCorePortReflectionEquiv p W).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramActualTaggedLastRootEquiv_kind (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortKind (gramActualTaggedLastRootEquiv n X).2.val=
      gramIntrinsicTaggedCorePortKind X.2.val := by
  change gramIntrinsicTaggedCorePortKind
    ((gramIntrinsicTaggedCorePortCyclicEquiv X.1.1 X.1.2.val (finCycle (Fin.last n))
      (finCycle_nextIndex (Fin.last n))).symm X.2.val)=_
  exact gramIntrinsicTaggedCorePortCyclicEquiv_symm_kind _ _ _ _ _

theorem gramActualTaggedLastRootEquiv_symm_kind (n : ℕ)
    (X : GramActualTaggedRootConfiguration (n+1)) :
    gramIntrinsicTaggedCorePortKind ((gramActualTaggedLastRootEquiv n).symm X).2.val=
      gramIntrinsicTaggedCorePortKind X.2.val := by
  have h := gramActualTaggedLastRootEquiv_kind n ((gramActualTaggedLastRootEquiv n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramActualTaggedLastSideReflection_kind (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortKind (gramActualTaggedLastSideReflection n X).2.val=
      gramIntrinsicTaggedCorePortKind X.2.val := by
  have h0 :
      gramIntrinsicTaggedCorePortKind (gramActualTaggedLastReflectionToZeroEquiv n X).2.val=
        gramIntrinsicTaggedCorePortKind X.2.val :=
    gramIntrinsicTaggedCorePortReflectionEquiv_symm_kind X.1.1 X.1.2.val X.2.val
  exact (gramActualTaggedLastRootEquiv_symm_kind n
    (gramActualTaggedLastReflectionToZeroEquiv n X)).trans h0

theorem gramActualTaggedLastSideReflection_symm_kind (n : ℕ)
    (X : GramActualTaggedLastRootConfiguration n) :
    gramIntrinsicTaggedCorePortKind ((gramActualTaggedLastSideReflection n).symm X).2.val=
      gramIntrinsicTaggedCorePortKind X.2.val := by
  have h := gramActualTaggedLastSideReflection_kind n ((gramActualTaggedLastSideReflection n).symm X)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem gramDirtyLastSourceState_reflected_long {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val) :
    2 < gramIntrinsicTaggedCorePortPhysicalLength (gramActualTaggedLastSideReflection n X).1.1
      (gramActualTaggedLastSideReflection n X).2.val := by
  rw [gramActualTaggedLastSideReflection_root_length]
  exact hl

noncomputable def gramDirtyLastSourceStateReader {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (π : Equiv.Perm (Fin 2)) : GramActualTaggedLastRootConfiguration (n+1) :=
  (gramActualTaggedLastSideReflection (n+1)).symm
    (gramDirtyLastStateReader (gramActualTaggedLastSideReflection n X)
      ((gramActualTaggedLastSideReflection_dirty n X).mpr hd)
      (gramDirtyLastSourceState_reflected_long X hl) π)

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (π : Equiv.Perm (Fin 2))
local notation "FX" => gramActualTaggedLastSideReflection n X
local notation "hdF" => Iff.mpr (gramActualTaggedLastSideReflection_dirty n X) hd
local notation "hlF" => gramDirtyLastSourceState_reflected_long X hl
local notation "Y" => gramDirtyLastStateReader FX hdF hlF π
local notation "Z" => gramDirtyLastSourceStateReader X hd hl π

theorem gramDirtyLastSourceStateReader_side :
    (gramIntrinsicTaggedCorePort_original (Z).2.val).2=
      (gramIntrinsicTaggedCorePort_original X.2.val).2 := by
  calc
    _=Fin.rev (gramIntrinsicTaggedCorePort_original (Y).2.val).2 :=
      gramActualTaggedLastSideReflection_symm_side (n+1) Y
    _=Fin.rev (gramIntrinsicTaggedCorePort_original (FX).2.val).2 :=
      congrArg (Fin.rev : Fin 2→ Fin 2) (gramDirtyLastStateReader_side FX hdF hlF π)
    _=_ := by rw [gramActualTaggedLastSideReflection_side,Fin.rev_rev]

theorem gramDirtyLastSourceStateReader_kind :
    gramIntrinsicTaggedCorePortKind (Z).2.val=gramIntrinsicTaggedCorePortKind X.2.val := by
  calc
    _=gramIntrinsicTaggedCorePortKind (Y).2.val :=
      gramActualTaggedLastSideReflection_symm_kind (n+1) Y
    _=gramIntrinsicTaggedCorePortKind (FX).2.val :=
      gramDirtyLastStateReader_kind FX hdF hlF π
    _=_ := gramActualTaggedLastSideReflection_kind n X

theorem gramDirtyLastSourceStateReader_root_length :
    gramIntrinsicTaggedCorePortPhysicalLength (Z).1.1 (Z).2.val=
      gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val+2 := by
  calc
    _=gramIntrinsicTaggedCorePortPhysicalLength (Y).1.1 (Y).2.val :=
      gramActualTaggedLastSideReflection_symm_root_length (n+1) Y
    _=gramIntrinsicTaggedCorePortPhysicalLength (FX).1.1 (FX).2.val+2 :=
      gramDirtyLastStateReader_root_length FX hdF hlF π
    _=_ := congrArg (fun t : ℕ=>t+2) (gramActualTaggedLastSideReflection_root_length n X)

theorem gramDirtyLastSourceStateReader_root_long :
    4 < gramIntrinsicTaggedCorePortPhysicalLength (Z).1.1 (Z).2.val := by
  rw [gramDirtyLastSourceStateReader_root_length]
  omega

theorem gramDirtyLastSourceStateReader_all_core
    (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v) :
    ∀v : GramIntrinsicDamagedVertex (Z).1.1,GramIntrinsicBridgeCore (Z).1.1 v :=
  (gramActualTaggedLastSideReflection_symm_all_core_iff (n+1) Y).mpr
    (gramDirtyLastStateReader_all_core FX hdF hlF π
      ((gramActualTaggedLastSideReflection_all_core_iff n X).mpr hfull))

theorem gramDirtyLastSourceStateReader_deficit :
    gramDimensionDeficit (Z).1.1=gramDimensionDeficit X.1.1 :=
  (gramActualTaggedLastSideReflection_symm_deficit (n+1) Y).trans
    ((gramDirtyLastStateReader_deficit FX hdF hlF π).trans
      (gramActualTaggedLastSideReflection_deficit n X))

theorem gramDirtyLastSourceStateReader_weight (d m : ℕ) :
    gramMinimalColorWeight (Z).1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight X.1 d m := by
  calc
    _=gramMinimalColorWeight (Y).1 d m :=
      gramActualTaggedLastSideReflection_symm_weight (n+1) Y d m
    _=((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight (FX).1 d m :=
      gramDirtyLastStateReader_weight FX hdF hlF π d m
    _=_ := congrArg (fun t : ℝ=>((m : ℝ)*(d : ℝ)⁻¹^2)*t)
      (gramActualTaggedLastSideReflection_weight n X d m)

end

theorem gramDirtyLastSourceStateReader_joint_injective {n : ℕ}
    (X Y : GramActualTaggedLastRootConfiguration n)
    (hdX : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
    (hdY : Fin.last n∈gramIntrinsicDirtyOriginalEdges Y.1.1)
    (hlX : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
    (hlY : 2 < gramIntrinsicTaggedCorePortPhysicalLength Y.1.1 Y.2.val)
    (σ τ : Equiv.Perm (Fin 2))
    (h : gramDirtyLastSourceStateReader X hdX hlX σ=
      gramDirtyLastSourceStateReader Y hdY hlY τ) : σ=τ ∧ X=Y := by
  have he := (gramActualTaggedLastSideReflection (n+1)).symm.injective h
  have hr := gramDirtyLastStateReader_joint_injective
    (gramActualTaggedLastSideReflection n X) (gramActualTaggedLastSideReflection n Y)
    ((gramActualTaggedLastSideReflection_dirty n X).mpr hdX)
    ((gramActualTaggedLastSideReflection_dirty n Y).mpr hdY)
    (gramDirtyLastSourceState_reflected_long X hlX)
    (gramDirtyLastSourceState_reflected_long Y hlY) σ τ he
  exact ⟨hr.1,(gramActualTaggedLastSideReflection n).injective hr.2⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `last_state_segments` -/

section

/-! # Actual dirty-state tags and computed segment metadata

The genuine minimum determines the equality cast to the raw reader.
Every actual tag and true component is transported. The active physical
fiber grows by two, all other fibers and normal forms stay unchanged,
and component kind is recovered from true original dirty membership.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramDirtyPatternEq
variable {k : ℕ} {p q : GramWickPattern k}

noncomputable def segmentEquiv (h : p=q) :
    GramIntrinsicCoreSegmentClass p≃GramIntrinsicCoreSegmentClass q := by
  cases h
  exact Equiv.refl _

theorem segmentEquiv_tag (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    segmentEquiv h (gramIntrinsicTaggedCorePortSegment p z)=
      gramIntrinsicTaggedCorePortSegment q (GramSafePatternEq.taggedPortEquiv h z) := by
  cases h
  rfl

theorem segmentPhysicalEdge_card (h : p=q) (C : GramIntrinsicCoreSegmentClass p) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge q (segmentEquiv h C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge p C) := by
  cases h
  rfl

theorem tagged_dirty_iff (h : p=q) (z : GramIntrinsicTaggedCorePort p) :
    (gramIntrinsicTaggedCorePort_original (GramSafePatternEq.taggedPortEquiv h z)).1∈
        gramIntrinsicDirtyOriginalEdges q ↔
      (gramIntrinsicTaggedCorePort_original z).1∈gramIntrinsicDirtyOriginalEdges p := by
  cases h
  rfl
end GramDirtyPatternEq

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration n)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (π : Equiv.Perm (Fin 2))
local notation "p" => Sigma.fst (Sigma.fst X)
local notation "W" => Subtype.val (Sigma.snd (Sigma.fst X))
local notation "z" => gramDirtyLastStateCanonicalRoot X
local notation "hd0" => gramDirtyLastStateCanonicalRoot_dirty X hd
local notation "hne0" => gramDirtyLastState_nonloop X hd hl
local notation "hz0" => gramDirtyLastStateCanonicalRoot_last X
local notation "Y" => gramDirtyLastStateReader X hd hl π
local notation "E0" => GramDirtyPatternEq.segmentEquiv (Eq.symm (Subtype.property (Sigma.snd (Sigma.fst X))))

noncomputable def gramDirtyLastStateReaderTaggedPortEquiv :
    GramIntrinsicTaggedCorePort X.1.1≃GramIntrinsicTaggedCorePort (Y).1.1 :=
  (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm).trans
    (gramCanonicalDirtyLastReaderTaggedPortEquiv p W z hd0 hne0 π hz0)

theorem gramDirtyLastStateReaderTaggedPortEquiv_root :
    gramDirtyLastStateReaderTaggedPortEquiv X hd hl π X.2.val=(Y).2.val :=
  gramCanonicalDirtyLastReaderTaggedPortEquiv_root p W z hd0 hne0 π hz0

theorem gramDirtyLastStateReaderTaggedPortEquiv_side (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastStateReaderTaggedPortEquiv X hd hl π w)).2=
      (gramIntrinsicTaggedCorePort_original w).2 :=
  (gramCanonicalDirtyLastReaderTaggedPortEquiv_side p W z hd0 hne0 π hz0
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)).trans
      (congrArg Prod.snd (GramSafePatternEq.taggedPortEquiv_original X.1.2.property.symm w))

theorem gramDirtyLastStateReaderTaggedPortEquiv_kind (w : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortKind (gramDirtyLastStateReaderTaggedPortEquiv X hd hl π w)=
      gramIntrinsicTaggedCorePortKind w :=
  (gramCanonicalDirtyLastReaderTaggedPortEquiv_kind p W z hd0 hne0 π hz0
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)).trans
      (gramSafePatternEq_taggedPort_kind X.1.2.property.symm w)

theorem gramDirtyLastStateReaderTaggedPortEquiv_dirty_iff (w : GramIntrinsicTaggedCorePort X.1.1) :
    (gramIntrinsicTaggedCorePort_original (gramDirtyLastStateReaderTaggedPortEquiv X hd hl π w)).1∈
        gramIntrinsicDirtyOriginalEdges (Y).1.1 ↔
      (gramIntrinsicTaggedCorePort_original w).1∈gramIntrinsicDirtyOriginalEdges X.1.1 :=
  (gramCanonicalDirtyLastReaderTaggedPortEquiv_dirty_iff p W z hd0 hne0 π hz0
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)).trans
      (GramDirtyPatternEq.tagged_dirty_iff X.1.2.property.symm w)

theorem gramDirtyLastStateReader_dirty :
    Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges (Y).1.1 := by
  have hi : (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
    rw [X.2.property]
    exact hd
  have h := (gramDirtyLastStateReaderTaggedPortEquiv_dirty_iff X hd hl π X.2.val).mpr hi
  rw [gramDirtyLastStateReaderTaggedPortEquiv_root,(Y).2.property] at h
  exact h

noncomputable def gramDirtyLastStateReaderSegmentEquiv :
    GramIntrinsicCoreSegmentClass X.1.1≃GramIntrinsicCoreSegmentClass (Y).1.1 :=
  (E0).trans (gramCanonicalDirtyLastReaderSegmentEquiv p W z hd0 hne0 π hz0)

theorem gramDirtyLastStateReaderTaggedPortEquiv_segment (w : GramIntrinsicTaggedCorePort X.1.1) :
    gramIntrinsicTaggedCorePortSegment (Y).1.1 (gramDirtyLastStateReaderTaggedPortEquiv X hd hl π w)=
      gramDirtyLastStateReaderSegmentEquiv X hd hl π (gramIntrinsicTaggedCorePortSegment X.1.1 w) := by
  have h := gramCanonicalDirtyLastReaderTaggedPortEquiv_segment p W z hd0 hne0 π hz0
    (GramSafePatternEq.taggedPortEquiv X.1.2.property.symm w)
  rw [←GramDirtyPatternEq.segmentEquiv_tag X.1.2.property.symm w] at h
  exact h

theorem gramDirtyLastStateReaderSegmentPhysicalEdge_card (C : GramIntrinsicCoreSegmentClass X.1.1) :
    Nat.card (GramIntrinsicSegmentPhysicalEdge (Y).1.1
        (gramDirtyLastStateReaderSegmentEquiv X hd hl π C))=
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)+
        if C=gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val then 2 else 0 := by
  have h := gramCanonicalDirtyLastReaderSegmentPhysicalEdge_card p W z hd0 hne0 π hz0 (E0 C)
  have hr : E0 (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)=
      gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) z :=
    GramDirtyPatternEq.segmentEquiv_tag X.1.2.property.symm X.2.val
  have hi : E0 C=gramIntrinsicTaggedCorePortSegment (gramMinimalPattern W) z ↔
      C=gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val := by
    rw [←hr]
    exact (E0).injective.eq_iff
  rw [GramDirtyPatternEq.segmentPhysicalEdge_card X.1.2.property.symm C] at h
  change Nat.card (GramIntrinsicSegmentPhysicalEdge
      (gramCanonicalDirtyLastReader p W z hd0 hne0 π hz0).1.1
      (gramCanonicalDirtyLastReaderSegmentEquiv p W z hd0 hne0 π hz0 (E0 C)))=_
  simpa only [hi] using h

theorem gramDirtyLastStateReaderSegmentStripLength_other (C : GramIntrinsicCoreSegmentClass X.1.1)
    (hC : C≠gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val) :
    gramIntrinsicSegmentStripLength (Y).1.1 (gramDirtyLastStateReaderSegmentEquiv X hd hl π C)=
      gramIntrinsicSegmentStripLength X.1.1 C := by
  apply GramCanonicalStripLength.decode_injective
  rw [gramIntrinsicSegmentStripLength_decode,gramIntrinsicSegmentStripLength_decode,
    gramDirtyLastStateReaderSegmentPhysicalEdge_card,ite_eq_right hC,Nat.add_zero]

theorem gramDirtyLastStateReaderSegmentStripLength_selected :
    (gramIntrinsicSegmentStripLength (Y).1.1
        (gramDirtyLastStateReaderSegmentEquiv X hd hl π
          (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))).base=
        (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)).base ∧
      (gramIntrinsicSegmentStripLength (Y).1.1
        (gramDirtyLastStateReaderSegmentEquiv X hd hl π
          (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val))).units=
        (gramIntrinsicSegmentStripLength X.1.1 (gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val)).units+1 := by
  let C := gramIntrinsicTaggedCorePortSegment X.1.1 X.2.val
  have hcard := gramDirtyLastStateReaderSegmentPhysicalEdge_card X hd hl π C
  rw [ite_eq_left rfl] at hcard
  have hn : gramIntrinsicSegmentStripLength (Y).1.1 (gramDirtyLastStateReaderSegmentEquiv X hd hl π C)=
      gramCanonicalStripLengthOf (Nat.card (GramIntrinsicSegmentPhysicalEdge X.1.1 C)+2) (by omega) := by
    apply GramCanonicalStripLength.decode_injective
    rw [gramIntrinsicSegmentStripLength_decode,gramCanonicalStripLengthOf_decode]
    exact hcard
  rw [hn]
  exact gramCanonicalStripLengthOf_add_two _
    (gramIntrinsicSegmentPhysicalEdge_card_pos X.1.1 C) hl

theorem gramDirtyLastStateReaderSegmentIsDirty_iff (C : GramIntrinsicCoreSegmentClass X.1.1) :
    gramIntrinsicSegmentIsDirty (Y).1.1 (Y).1.2.val (gramDirtyLastStateReaderSegmentEquiv X hd hl π C) ↔
      gramIntrinsicSegmentIsDirty X.1.1 X.1.2.val C := by
  have hA : (gramIntrinsicCoreAttachments X.1.1).Nonempty :=
    ⟨X.2.val.1.val,X.2.val.1.property⟩
  exact gramIntrinsicSegmentKind_transport_of_tagged X.1.1 (Y).1.1 X.1.2.val (Y).1.2.val
    (by omega) hA (gramDirtyLastStateReaderTaggedPortEquiv X hd hl π)
    (gramDirtyLastStateReaderSegmentEquiv X hd hl π)
    (fun w=>gramDirtyLastStateReaderTaggedPortEquiv_segment X hd hl π w)
    (fun w=>gramDirtyLastStateReaderTaggedPortEquiv_dirty_iff X hd hl π w) C

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
