import graph.offdiag.gram.dirty.last_state_segments

/-!
# Source last writer

This module collects the following parts, each in its own section:

- `target_last_writer`: A genuine dirty target writer and its enabled lower state
- `source_last_writer`: Actual source dirty erasure and full independent reconstruction
-/

/-! ## `target_last_writer` -/

section

/-! # A genuine dirty target writer and its enabled lower state

The actual long target boundary determines the singleton erasure, its
orientation, and the complete lower tagged minimum. Exact physical
length+2 proves that the computed lower state is enabled. Its independent
reader reconstructs the entire original state.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramDirtyLastStateReader_old {n : ℕ}
    (p : GramWickPattern (n+1)) (W : GramPatternPairing p)
    (z : GramIntrinsicTaggedCorePort (gramMinimalPattern W))
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramMinimalPattern W))
    (hne : Quotient.mk (gramMinimalPattern W).sample (Fin.last n)≠
      Quotient.mk (gramMinimalPattern W).sample (0 : Fin (n+1)))
    (hz : (gramIntrinsicTaggedCorePort_original z).1=Fin.last n)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramMinimalPattern W) z)
    (π : Equiv.Perm (Fin 2)) :
    gramDirtyLastStateReader (gramDirtyReaderOldLastState p W z hz) hd hl π=
      gramCanonicalDirtyLastReader p W z hd hne π hz := by
  apply gramActualTaggedLastRootConfiguration_ext
  · rfl
  · exact (gramDirtyLastStateReader_side (gramDirtyReaderOldLastState p W z hz) hd hl π).trans
      (gramCanonicalDirtyLastReader_side p W π hd hne z hz).symm
  · exact (gramDirtyLastStateReader_kind (gramDirtyReaderOldLastState p W z hz) hd hl π).trans
      (gramCanonicalDirtyLastReader_kind p W π hd hne z hz).symm

theorem gramDirtyLastState_original_dirty {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration n)
    (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges X.1.1) :
    (gramIntrinsicTaggedCorePort_original X.2.val).1∈gramIntrinsicDirtyOriginalEdges X.1.1 := by
  rw [X.2.property]
  exact hd

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration (n+1))
  (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v)
  (hd : Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 4 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (ht : (gramIntrinsicTaggedCorePort_original X.2.val).2=1)
local notation "A" => Sigma.fst X
local notation "z" => Subtype.val (Sigma.snd X)
local notation "hdz" => gramDirtyLastState_original_dirty X hd
local notation "Q" => gramMarkedDirtyBoundaryErased A hfull z hdz hl
local notation "zold" => gramMarkedDirtyBoundaryErasedRootTag A hfull z hdz hl
local notation "π" => gramMarkedDirtyBoundaryOrientation A hfull z hdz hl
local notation "hdQ" => gramMarkedDirtyBoundaryErased_dirty A hfull z hdz hl
local notation "hneQ" => gramMarkedDirtyBoundaryErased_samples_ne A hfull z hdz hl
local notation "hzQ" => congrArg Prod.fst
  (gramMarkedDirtyTargetErasedRoot_original A hfull z hdz hl ht)

noncomputable def gramDirtyTargetLastLowerState : GramActualTaggedLastRootConfiguration n :=
  gramDirtyReaderOldLastState (Q).1 (Q).2.val zold hzQ

noncomputable def gramDirtyTargetLastOrientation : Equiv.Perm (Fin 2) := π

local notation "Y" => gramDirtyTargetLastLowerState X hfull hd hl ht

theorem gramDirtyTargetLastLowerState_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (Y).1.1 := hdQ

theorem gramDirtyTargetLastLowerState_all_core :
    ∀v : GramIntrinsicDamagedVertex (Y).1.1,GramIntrinsicBridgeCore (Y).1.1 v :=
  gramMarkedDirtyBoundaryErased_all_core A hfull z hdz hl

theorem gramDirtyTargetLastLowerState_side :
    (gramIntrinsicTaggedCorePort_original (Y).2.val).2=1 :=
  congrArg Prod.snd (gramMarkedDirtyTargetErasedRoot_original A hfull z hdz hl ht)

theorem gramDirtyTargetLastLowerState_root_length :
    gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val=
      gramIntrinsicTaggedCorePortPhysicalLength (Y).1.1 (Y).2.val+2 := by
  have h := gramCanonicalDirtyLastReader_root_length (Q).1 (Q).2.val zold π hdQ hneQ hzQ
  change gramIntrinsicTaggedCorePortPhysicalLength
      (gramCanonicalDirtyLastReader (Q).1 (Q).2.val zold hdQ hneQ π hzQ).1.1
      (gramCanonicalDirtyLastReader (Q).1 (Q).2.val zold hdQ hneQ π hzQ).2.val=
        gramIntrinsicTaggedCorePortPhysicalLength (Y).1.1 (Y).2.val+2 at h
  rw [gramMarkedDirtyTarget_last_state_roundtrip A hfull z hdz hl ht X.2.property] at h
  exact h

theorem gramDirtyTargetLastLowerState_long :
    2 < gramIntrinsicTaggedCorePortPhysicalLength (Y).1.1 (Y).2.val := by
  have h := gramDirtyTargetLastLowerState_root_length X hfull hd hl ht
  omega

theorem gramDirtyTargetLastLowerState_deficit :
    gramDimensionDeficit (Y).1.1=gramDimensionDeficit X.1.1 :=
  gramMarkedDirtyBoundaryErased_deficit A hfull z hdz hl

theorem gramDirtyTargetLastLowerState_weight (d m : ℕ) :
    gramMinimalColorWeight X.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight (Y).1 d m := by
  have h := gramMarkedDirtyBoundaryErased_weight A hfull z hdz hl d m
  rw [gramMinimalColorWeight_eq_generated,gramMinimalColorWeight_eq_generated] at h ⊢
  exact h

theorem gramDirtyTargetLast_reader_roundtrip :
    gramDirtyLastStateReader Y (gramDirtyTargetLastLowerState_dirty X hfull hd hl ht)
      (gramDirtyTargetLastLowerState_long X hfull hd hl ht)
      (gramDirtyTargetLastOrientation X hfull hd hl)=X := by
  exact (gramDirtyLastStateReader_old (Q).1 (Q).2.val zold hdQ hneQ hzQ
    (gramDirtyTargetLastLowerState_long X hfull hd hl ht) π).trans
      (gramMarkedDirtyTarget_last_state_roundtrip A hfull z hdz hl ht X.2.property)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `source_last_writer` -/

section

/-! # Actual source dirty erasure and full independent reconstruction

Reflect the actual source-rooted long word into the genuine target chart,
erase there, and undo the fixed last-side reflection on the lower state.
The lower enabled domain follows from actual physical lengths. The
source reader reconstructs all raw mates and the original enriched tag.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

private theorem conjugateProofReader_apply_symm
    {A B O : Type*} (E : A≃A) (F : B≃B) (P Q : A→ Prop)
    (reader : (a : A)→ P a→ Q a→ O→ B)
    (hp : ∀a,P a→ P (E a)) (hq : ∀a,Q a→ Q (E a))
    (Y : A) (hpY : P Y) (hqY : Q Y)
    (hp0 : P (E.symm Y)) (hq0 : Q (E.symm Y)) (o : O) :
    F.symm (reader (E (E.symm Y)) (hp _ hp0) (hq _ hq0) o)=
      F.symm (reader Y hpY hqY o) := by
  let D := {a : A // P a ∧ Q a}
  have h : (⟨E (E.symm Y),hp _ hp0,hq _ hq0⟩ : D)=⟨Y,hpY,hqY⟩ :=
    Subtype.ext (E.apply_symm_apply Y)
  exact congrArg (fun d : D=>F.symm (reader d.val d.property.1 d.property.2 o)) h

private theorem dirtySourceInverse_long {n : ℕ}
    (Y : GramActualTaggedLastRootConfiguration n)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength Y.1.1 Y.2.val) :
    2 < gramIntrinsicTaggedCorePortPhysicalLength
      ((gramActualTaggedLastSideReflection n).symm Y).1.1
      ((gramActualTaggedLastSideReflection n).symm Y).2.val := by
  rw [gramActualTaggedLastSideReflection_symm_root_length]
  exact hl

private theorem dirtySourceReader_rebuild {n : ℕ}
    (X : GramActualTaggedLastRootConfiguration (n+1))
    (Y : GramActualTaggedLastRootConfiguration n)
    (hdY : Fin.last n∈gramIntrinsicDirtyOriginalEdges Y.1.1)
    (hlY : 2 < gramIntrinsicTaggedCorePortPhysicalLength Y.1.1 Y.2.val)
    (π : Equiv.Perm (Fin 2))
    (hrec : gramDirtyLastStateReader (n:=n) Y hdY hlY π=gramActualTaggedLastSideReflection (n+1) X) :
    gramDirtyLastSourceStateReader (n:=n) ((gramActualTaggedLastSideReflection n).symm Y)
      ((gramActualTaggedLastSideReflection_symm_dirty n Y).mpr hdY)
      (dirtySourceInverse_long Y hlY) π=X := by
  unfold gramDirtyLastSourceStateReader
  calc
    _=(gramActualTaggedLastSideReflection (n+1)).symm (gramDirtyLastStateReader (n:=n) Y hdY hlY π) :=
      conjugateProofReader_apply_symm
        (gramActualTaggedLastSideReflection n) (gramActualTaggedLastSideReflection (n+1))
        (fun Z : GramActualTaggedLastRootConfiguration n=>Fin.last n∈gramIntrinsicDirtyOriginalEdges Z.1.1)
        (fun Z : GramActualTaggedLastRootConfiguration n=>2 < gramIntrinsicTaggedCorePortPhysicalLength Z.1.1 Z.2.val)
        (fun Z hD hL o=>gramDirtyLastStateReader Z hD hL o)
        (fun Z hD=>(gramActualTaggedLastSideReflection_dirty n Z).mpr hD)
        (fun Z hL=>gramDirtyLastSourceState_reflected_long Z hL)
        Y hdY hlY
        ((gramActualTaggedLastSideReflection_symm_dirty n Y).mpr hdY)
        (dirtySourceInverse_long Y hlY) π
    _=(gramActualTaggedLastSideReflection (n+1)).symm
        (gramActualTaggedLastSideReflection (n+1) X) :=
      congrArg (gramActualTaggedLastSideReflection (n+1)).symm hrec
    _=X := (gramActualTaggedLastSideReflection (n+1)).symm_apply_apply X

section
variable {n : ℕ} (X : GramActualTaggedLastRootConfiguration (n+1))
  (hfull : ∀v : GramIntrinsicDamagedVertex X.1.1,GramIntrinsicBridgeCore X.1.1 v)
  (hd : Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges X.1.1)
  (hl : 4 < gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val)
  (hs : (gramIntrinsicTaggedCorePort_original X.2.val).2=0)
local notation "FX" => gramActualTaggedLastSideReflection (n+1) X

include hfull in
theorem gramDirtySourceLast_reflected_all_core :
    ∀v : GramIntrinsicDamagedVertex (FX).1.1,GramIntrinsicBridgeCore (FX).1.1 v :=
  (gramActualTaggedLastSideReflection_all_core_iff (n+1) X).mpr hfull

include hd in
theorem gramDirtySourceLast_reflected_dirty :
    Fin.last (n+1)∈gramIntrinsicDirtyOriginalEdges (FX).1.1 :=
  (gramActualTaggedLastSideReflection_dirty (n+1) X).mpr hd

include hl in
theorem gramDirtySourceLast_reflected_long :
    4 < gramIntrinsicTaggedCorePortPhysicalLength (FX).1.1 (FX).2.val := by
  rw [gramActualTaggedLastSideReflection_root_length]
  exact hl

include hs in
theorem gramDirtySourceLast_reflected_target :
    (gramIntrinsicTaggedCorePort_original (FX).2.val).2=1 := by
  rw [gramActualTaggedLastSideReflection_side,hs]
  rfl

local notation "hfF" => gramDirtySourceLast_reflected_all_core X hfull
local notation "hdF" => gramDirtySourceLast_reflected_dirty X hd
local notation "hlF" => gramDirtySourceLast_reflected_long X hl
local notation "htF" => gramDirtySourceLast_reflected_target X hs
local notation "Y" => gramDirtyTargetLastLowerState FX hfF hdF hlF htF

noncomputable def gramDirtySourceLastLowerState : GramActualTaggedLastRootConfiguration n :=
  (gramActualTaggedLastSideReflection n).symm Y

noncomputable def gramDirtySourceLastOrientation : Equiv.Perm (Fin 2) :=
  gramDirtyTargetLastOrientation FX hfF hdF hlF

local notation "Z" => gramDirtySourceLastLowerState X hfull hd hl hs

theorem gramDirtySourceLastLowerState_dirty :
    Fin.last n∈gramIntrinsicDirtyOriginalEdges (Z).1.1 :=
  (gramActualTaggedLastSideReflection_symm_dirty n Y).mpr
    (gramDirtyTargetLastLowerState_dirty FX hfF hdF hlF htF)

theorem gramDirtySourceLastLowerState_all_core :
    ∀v : GramIntrinsicDamagedVertex (Z).1.1,GramIntrinsicBridgeCore (Z).1.1 v :=
  (gramActualTaggedLastSideReflection_symm_all_core_iff n Y).mpr
    (gramDirtyTargetLastLowerState_all_core FX hfF hdF hlF htF)

theorem gramDirtySourceLastLowerState_side :
    (gramIntrinsicTaggedCorePort_original (Z).2.val).2=0 := by
  calc
    _=Fin.rev (gramIntrinsicTaggedCorePort_original (Y).2.val).2 :=
      gramActualTaggedLastSideReflection_symm_side n Y
    _=Fin.rev (1 : Fin 2) := congrArg (Fin.rev : Fin 2→ Fin 2)
      (gramDirtyTargetLastLowerState_side FX hfF hdF hlF htF)
    _=0 := rfl

theorem gramDirtySourceLastLowerState_root_length :
    gramIntrinsicTaggedCorePortPhysicalLength X.1.1 X.2.val=
      gramIntrinsicTaggedCorePortPhysicalLength (Z).1.1 (Z).2.val+2 := by
  calc
    _=gramIntrinsicTaggedCorePortPhysicalLength (FX).1.1 (FX).2.val :=
      (gramActualTaggedLastSideReflection_root_length (n+1) X).symm
    _=gramIntrinsicTaggedCorePortPhysicalLength (Y).1.1 (Y).2.val+2 :=
      gramDirtyTargetLastLowerState_root_length FX hfF hdF hlF htF
    _=_ := congrArg (fun t : ℕ=>t+2)
      (gramActualTaggedLastSideReflection_symm_root_length n Y).symm

theorem gramDirtySourceLastLowerState_long :
    2 < gramIntrinsicTaggedCorePortPhysicalLength (Z).1.1 (Z).2.val := by
  have h := gramDirtySourceLastLowerState_root_length X hfull hd hl hs
  omega

theorem gramDirtySourceLastLowerState_deficit :
    gramDimensionDeficit (Z).1.1=gramDimensionDeficit X.1.1 :=
  (gramActualTaggedLastSideReflection_symm_deficit n Y).trans
    ((gramDirtyTargetLastLowerState_deficit FX hfF hdF hlF htF).trans
      (gramActualTaggedLastSideReflection_deficit (n+1) X))

theorem gramDirtySourceLastLowerState_weight (d m : ℕ) :
    gramMinimalColorWeight X.1 d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight (Z).1 d m := by
  calc
    _=gramMinimalColorWeight (FX).1 d m :=
      (gramActualTaggedLastSideReflection_weight (n+1) X d m).symm
    _=((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight (Y).1 d m :=
      gramDirtyTargetLastLowerState_weight FX hfF hdF hlF htF d m
    _=_ := congrArg (fun t : ℝ=>((m : ℝ)*(d : ℝ)⁻¹^2)*t)
      (gramActualTaggedLastSideReflection_symm_weight n Y d m).symm

theorem gramDirtySourceLast_reader_roundtrip :
    gramDirtyLastSourceStateReader Z (gramDirtySourceLastLowerState_dirty X hfull hd hl hs)
      (gramDirtySourceLastLowerState_long X hfull hd hl hs)
      (gramDirtySourceLastOrientation X hfull hd hl)=X := by
  exact dirtySourceReader_rebuild X Y
    (gramDirtyTargetLastLowerState_dirty FX hfF hdF hlF htF)
    (gramDirtyTargetLastLowerState_long FX hfF hdF hlF htF)
    (gramDirtySourceLastOrientation X hfull hd hl)
    (gramDirtyTargetLast_reader_roundtrip FX hfF hdF hlF htF)

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
