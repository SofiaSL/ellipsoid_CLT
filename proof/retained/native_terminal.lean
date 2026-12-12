import proof.retained.codec
import graph.multi.walk.clean.open_writer_boundary
import graph.wick.matching_edge_chart
import graph.finite.exceptional_count
import graph.offdiag.schur.retained.native_forest_response

/-!
# Native terminal

This module collects the following parts, each in its own section:

- `terminal_family`: Exact signed mass of the complete actual oriented-label fiber at one original copy profile and run count. All 2^N*N! labels are included.
- `native_terminal`
-/

/-! ## `terminal_family` -/

section

/-! Exact signed mass of the complete actual oriented-label fiber at
one original copy profile and run count. All 2^N*N! labels are included. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState
open MultiWalkSource
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]
variable {r : F→ℕ} {α : F→ Attachment R I} {N : ℕ}
noncomputable local instance (l : I→ℕ) : Fintype (RawPairing r l):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) (P : RawPairing r l) :
    Fintype (CleanRunLabels r α l P N):=Fintype.ofFinite _
noncomputable local instance (l : I→ℕ) :
    Fintype {X : actualProtectedCleanState r α N // X.length=l}:=Fintype.ofFinite _

noncomputable local instance (l : I→ℕ) :
    Fintype {c : CleanStreamCode r α N // cleanStreamProfile c=l}:=Fintype.ofFinite _

noncomputable def fixedLengthRaw (l : I→ℕ)
    (X : {X : actualProtectedCleanState r α N // X.length=l}) : RawPairing r l:=
  (fixedLengthDataEquiv l X).1

omit [Fintype F] in
private theorem cleanRowsLabel_card (l : I→ℕ) (P : RawPairing r l) :
    Nat.card {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}=
      if NoSingletonOutsideProtected r α l P then Nat.card (CleanRunLabels r α l P N) else 0:=by
  by_cases h : NoSingletonOutsideProtected r α l P
  · have e : {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}≃
        CleanRunLabels r α l P N:=
      ⟨Subtype.val,fun E=>⟨E,h⟩,fun _=>rfl,fun _=>rfl⟩
    simpa only [h,ite_true] using Nat.card_congr e
  · let : IsEmpty {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}:=
      ⟨fun E=>h E.property⟩
    simp only [h,ite_false,Nat.card_of_isEmpty]

theorem sum_fixedLengthRaw_labels (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑X : {X : actualProtectedCleanState r α N // X.length=l},f (fixedLengthRaw l X))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonOutsideProtected r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hsum : (∑X : {X : actualProtectedCleanState r α N // X.length=l},f (fixedLengthRaw l X))=
      ∑P : RawPairing r l,∑E : {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P},f P:=by
    calc
      _=∑z : (ΣP : RawPairing r l,{_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}),f z.1:=by
        simpa only [fixedLengthRaw,Equiv.apply_symm_apply] using
          ((fixedLengthDataEquiv l).symm.sum_comp
            (fun X : {X : actualProtectedCleanState r α N // X.length=l}=>f (fixedLengthRaw l X))).symm
      _=_:=Fintype.sum_sigma _
  rw [hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    cleanRowsLabel_card,cleanRunLabels_card_at]
  by_cases hr : NoSingletonOutsideProtected r α l P <;>
    by_cases hN : N=cleanRunCount r α l P <;>
      simp [hr,hN,eq_comm]

/-- Exact complete signed stream mass on the original joint length fiber. -/
theorem sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))=
      ((2^N*N.factorial : ℕ) : ℝ)*∑P : RawPairing r l,
        if NoSingletonOutsideProtected r α l P ∧cleanRunCount r α l P=N then f P else 0:=
  (sum_fixedLength_cleanStreams l (fun X=>f (fixedLengthRaw l X))).symm.trans
    (sum_fixedLengthRaw_labels l f)

theorem normalized_sum_fixedLengthRaw_cleanStreams (l : I→ℕ) (f : RawPairing r l→ℝ) :
    (∑c : {c : CleanStreamCode r α N // cleanStreamProfile c=l},
      f (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c)))/
      ((2^N*N.factorial : ℕ) : ℝ)=
      ∑P : RawPairing r l,if NoSingletonOutsideProtected r α l P ∧cleanRunCount r α l P=N then f P else 0:=by
  have hf : (((2^N*N.factorial : ℕ) : ℝ))≠0:=by
    exact_mod_cast (Nat.mul_pos (pow_pos (by decide : 0<(2 : ℕ)) N) (Nat.factorial_pos N)).ne'
  rw [sum_fixedLengthRaw_cleanStreams]
  exact mul_div_cancel_left₀ _ hf

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.actualProtectedCleanState

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained
open MultiWalkSource BoundedProfile InitialWrapHermite
variable {F R I : Type} [Fintype F] [Fintype R] [Fintype I]

/-- Actual original zero-unit states, restricted by their computed dirty
edge and physical-row continuation resources. No length cap is supplied. -/
def ResourceTerminal (r : F→ℕ) (α : F→ Attachment R I) (D H N : ℕ) :=
  {X : actualProtectedCleanState r α N //
    (∀i,X.units i=0) ∧ Nat.card (DirtyEdge r X.length X.raw) ≤ D ∧
      quotientContinuationCost (rowSetoid r α X.length X.raw) ≤ H}

abbrev resourceLengthBudget (I : Type) [Fintype I] (D H : ℕ) :=
  2*D+Fintype.card I+3*H

noncomputable def resourceSlotBudget (r : F→ℕ) (D H : ℕ) : ℕ :=
  Nat.card (GlobalSlots r)+4*resourceLengthBudget I D H+1

omit [Fintype F] in
theorem resourceTerminal_length_le (r : F→ℕ) (α : F→ Attachment R I)
    (D H N : ℕ) (T : ResourceTerminal r α D H N) :
    (∑j,T.val.length j) ≤ resourceLengthBudget I D H := by
  have h:=protected_no_units_total_le_dirty_row_charge T.val T.property.1
  have hd:=T.property.2.1
  have hh:=T.property.2.2
  dsimp only [resourceLengthBudget]
  omega

noncomputable def resourceTerminalLengthCode (r : F→ℕ) (α : F→ Attachment R I)
    (D H N : ℕ) (T : ResourceTerminal r α D H N) :
    ΣL : BoundedNatProfile I (resourceLengthBudget I D H),
      {X : actualProtectedCleanState r α N // X.length=L.val} :=
  ⟨⟨T.val.length,resourceTerminal_length_le r α D H N T⟩,⟨T.val,rfl⟩⟩

omit [Fintype F] in
theorem resourceTerminalLengthCode_injective (r : F→ℕ) (α : F→ Attachment R I)
    (D H N : ℕ) : Function.Injective (resourceTerminalLengthCode r α D H N) := by
  intro T U h
  apply Subtype.ext
  exact congrArg (fun C : (ΣL : BoundedNatProfile I (resourceLengthBudget I D H),
    {X : actualProtectedCleanState r α N // X.length=L.val})=>C.2.val) h

instance resourceTerminal_finite (r : F→ℕ) (α : F→ Attachment R I)
    (D H N : ℕ) : Finite (ResourceTerminal r α D H N) :=
  Finite.of_injective (resourceTerminalLengthCode r α D H N)
    (resourceTerminalLengthCode_injective r α D H N)

theorem slots_card_source_add_walks (r : F→ℕ) (l : I→ℕ) :
    Nat.card (GlobalSlots (MultiWalkSource.degree r l))=Nat.card (GlobalSlots r)+4*(∑j,l j) := by
  have hr : Nat.card (GlobalSlots r)=∑f : F,r f := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
  rw [Nat.card_sigma]
  simp only [Nat.card_fin,Fintype.sum_sum_type,MultiWalkSource.degree,Sum.elim_inl,Sum.elim_inr]
  rw [hr]
  congr 1
  rw [Fintype.sum_sigma]
  calc
    _=∑j : I,4*l j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,mul_one,Nat.cast_id]
      omega
    _=_ := (Finset.mul_sum Finset.univ l 4).symm

noncomputable local instance (r : F→ℕ) (l : I→ℕ) : Fintype (RawPairing r l) := Fintype.ofFinite _
noncomputable local instance (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (N : ℕ) :
    Fintype {X : actualProtectedCleanState r α N // X.length=l} := Fintype.ofFinite _
noncomputable local instance (B : ℕ) : Fintype (BoundedNatProfile I B) := Fintype.ofFinite _

/-- The entire oriented-label factor cancels exactly; no selected label is
used as a replacement for the original ALL-label fiber. -/
theorem fixedLengthState_card_le_labels_mul_raw (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (N : ℕ) :
    Nat.card {X : actualProtectedCleanState r α N // X.length=l} ≤
      (2^N*N.factorial)*Nat.card (RawPairing r l) := by
  rw [Nat.card_congr (actualProtectedCleanState.fixedLengthDataEquiv (r:=r) (α:=α) (N:=N) l),
    Nat.card_sigma]
  calc
    _ ≤ ∑_P : RawPairing r l,2^N*N.factorial := by
      apply Finset.sum_le_sum
      intro P hP
      by_cases hrows : NoSingletonOutsideProtected r α l P
      · let e : {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P}≃
          CleanRunLabels r α l P N :=
          ⟨Subtype.val,fun E=>⟨E,hrows⟩,fun _=>rfl,fun _=>rfl⟩
        rw [Nat.card_congr e,cleanRunLabels_card_at]
        split_ifs <;> omega
      · let : IsEmpty {_E : CleanRunLabels r α l P N // NoSingletonOutsideProtected r α l P} :=
          ⟨fun E=>hrows E.property⟩
        simp only [Nat.card_of_isEmpty,Nat.zero_le]
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id];ac_rfl

theorem rawPairing_card_le_resource_slots (r : F→ℕ) (D H : ℕ) (l : I→ℕ)
    (hl : (∑j,l j) ≤ resourceLengthBudget I D H) :
    Nat.card (RawPairing r l) ≤ resourceSlotBudget (I:=I) r D H^
      (resourceSlotBudget (I:=I) r D H/2) := by
  have hs : Fintype.card (GlobalSlots (MultiWalkSource.degree r l)) ≤ resourceSlotBudget (I:=I) r D H := by
    rw [←Nat.card_eq_fintype_card,slots_card_source_add_walks]
    dsimp only [resourceSlotBudget]
    omega
  have hb : 0 < resourceSlotBudget (I:=I) r D H := by
    unfold resourceSlotBudget
    omega
  exact (Wick.pairing_card_le_cap_pow_half (fun z : GlobalSlots (MultiWalkSource.degree r l)=>z.1) _ hs).trans
    (Nat.pow_le_pow_right hb (Nat.div_le_div_right hs))

/-- Complete cardinality of the actual resource-bounded terminal family.
The only source size here is its ORIGINAL retained slot count. -/
theorem resourceTerminal_card_le (r : F→ℕ) (α : F→ Attachment R I) (D H N : ℕ) :
    Nat.card (ResourceTerminal r α D H N) ≤
      (2^N*N.factorial)*(2^(Fintype.card I+resourceLengthBudget I D H)*
        resourceSlotBudget (I:=I) r D H^(resourceSlotBudget (I:=I) r D H/2)) := by
  have hc:=Nat.card_le_card_of_injective (resourceTerminalLengthCode r α D H N)
    (resourceTerminalLengthCode_injective r α D H N)
  rw [Nat.card_sigma] at hc
  have hp : Nat.card (BoundedNatProfile I (resourceLengthBudget I D H)) ≤
      2^(Fintype.card I+resourceLengthBudget I D H) :=
    (boundedNatProfile_card_le_choose I _).trans (Nat.choose_le_two_pow _ _)
  calc
    _ ≤ _ := hc
    _ ≤ ∑_L : BoundedNatProfile I (resourceLengthBudget I D H),
        (2^N*N.factorial)*(resourceSlotBudget (I:=I) r D H^
          (resourceSlotBudget (I:=I) r D H/2)) := by
      apply Finset.sum_le_sum
      intro L hL
      exact (fixedLengthState_card_le_labels_mul_raw r α L.val N).trans
        (Nat.mul_le_mul_left _ (rawPairing_card_le_resource_slots r D H L.val L.property))
    _=Nat.card (BoundedNatProfile I (resourceLengthBudget I D H))*
        ((2^N*N.factorial)*(resourceSlotBudget (I:=I) r D H^
          (resourceSlotBudget (I:=I) r D H/2))) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
    _ ≤ _ := by
      calc
        _ ≤ (2^(Fintype.card I+resourceLengthBudget I D H))*
          ((2^N*N.factorial)*(resourceSlotBudget (I:=I) r D H^
            (resourceSlotBudget (I:=I) r D H/2))) := Nat.mul_le_mul_right _ hp
        _ = _ := by ac_rfl

theorem resourceTerminal_normalized_card_le (r : F→ℕ) (α : F→ Attachment R I) (D H N : ℕ) :
    (Nat.card (ResourceTerminal r α D H N) : ℝ)/((2^N*N.factorial : ℕ) : ℝ) ≤
      (2 : ℝ)^(Fintype.card I+resourceLengthBudget I D H)*
        (resourceSlotBudget (I:=I) r D H : ℝ)^(resourceSlotBudget (I:=I) r D H/2) := by
  have hp : (0 : ℝ) < ((2^N*N.factorial : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hp).mpr
  have h:=resourceTerminal_card_le r α D H N
  have hh : (Nat.card (ResourceTerminal r α D H N) : ℝ) ≤
      ((2^N*N.factorial : ℕ) : ℝ)*
        ((2 : ℝ)^(Fintype.card I+resourceLengthBudget I D H)*
          (resourceSlotBudget (I:=I) r D H : ℝ)^(resourceSlotBudget (I:=I) r D H/2)) := by
    exact_mod_cast h
  nlinarith [hh]

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained

end

/-! ## `native_terminal` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.NativeTerminal
open InitialWrapHermite MultiWalkSource HorizontalSpaceSupport
open CompressedLiftGram.RetainedLift
open CompressedLiftGram.RetainedLift.NativePath
variable {K q d m N : ℕ}

/-- The fixed original retained source alphabet has no arm-length cost. -/
theorem source_slots_card (τ : Fin K→ FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (GlobalSlots (sourceDegree τ))=4*((∑b : Fin K,(τ b).squares)+2*K) := by
  let l : ArmIndex K→ℕ:=fun _=>0
  have hs:=slots_card_source_add_walks (sourceDegree τ) l
  simp only [l,Finset.sum_const_zero,mul_zero,add_zero] at hs
  calc
    _=Nat.card (GlobalSlots (MultiWalkSource.degree (sourceDegree τ) l)):=hs.symm
    _=Nat.card (ComponentPalette.Slot τ (LeftLength l) (RightLength l)):=
      Nat.card_congr (flatSlotEquiv τ l)
    _=4*Physical.physicalRowCount τ (LeftLength l) (RightLength l):=
      Physical.slot_card τ (LeftLength l) (RightLength l) hshape
    _=_:=by
      simp only [Physical.physicalRowCount,LeftLength,RightLength,l,Nat.add_zero,
        Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      omega

abbrev Terminal (τ : Fin K→ FramedShape) (D H N : ℕ) :=
  ResourceTerminal (sourceDegree τ) (sourceAttachment τ) D H N
abbrev terminalLengthBudget (K D H : ℕ) :=2*D+2*K+3*H
noncomputable def terminalSlotBudget (τ : Fin K→ FramedShape) (D H : ℕ) :=
  4*((∑b : Fin K,(τ b).squares)+2*K)+4*terminalLengthBudget K D H+1

theorem normalized_card_le (τ : Fin K→ FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (D H N : ℕ) :
    (Nat.card (Terminal τ D H N) : ℝ)/((2^N*N.factorial : ℕ) : ℝ) ≤
      (2 : ℝ)^(2*K+terminalLengthBudget K D H)*
        (terminalSlotBudget τ D H : ℝ)^(terminalSlotBudget τ D H/2) := by
  have h:=resourceTerminal_normalized_card_le (sourceDegree τ) (sourceAttachment τ) D H N
  simpa only [Terminal,resourceSlotBudget,source_slots_card τ hshape,resourceLengthBudget,
    Fintype.card_sum,Fintype.card_fin,terminalLengthBudget,terminalSlotBudget,
    show K+K=2*K by omega] using h

/-- Literal original previous-arm gates and the computed G selector can be
kept inside the same finite actual terminal family. -/
abbrev ResponseTerminal (τ : Fin K→ FramedShape) (S : Finset (ArmIndex K))
    (G D H N : ℕ) :=
  {T : Terminal τ D H N //ResponseGate τ T.val.length S G T.val.raw}

theorem normalized_responseTerminal_card_le (τ : Fin K→ FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (S : Finset (ArmIndex K))
    (G D H N : ℕ) :
    (Nat.card (ResponseTerminal τ S G D H N) : ℝ)/((2^N*N.factorial : ℕ) : ℝ) ≤
      (2 : ℝ)^(2*K+terminalLengthBudget K D H)*
        (terminalSlotBudget τ D H : ℝ)^(terminalSlotBudget τ D H/2) := by
  apply le_trans _ (normalized_card_le τ hshape D H N)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (Subtype.val : ResponseTerminal τ S G D H N→ Terminal τ D H N) Subtype.val_injective

end EllipsoidFitting.Graph.RemainingScaffold.ProtectedRetained.NativeTerminal

end
