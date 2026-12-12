import graph.vertical.root.pair.intrinsic.writer
import graph.vertical.root.pair.intrinsic.global_extension_maps
import graph.multi.walk.clean.full_signed_family

/-!
# Terminal global witness

This module collects the following parts, each in its own section:

- `unit_writer_compact_proper`: The complete numerical properness iff for the actual combined unit writer, using the very same row/full-circle class chart as the intrinsic reconstruction.
- `global_witness_extension`: One genuine writer extends the entire coherent global witness, including its literal primary cells and full numerical properness law.
- `terminal_global_witness`: The actual canonical strip relation supplies one coherent global witness. Every chart and every numerical/coherence law is projected from that same output, after the complete finite induction has been
-/

/-! ## `unit_writer_compact_proper` -/

section

/-! The complete numerical properness iff for the actual combined
unit writer, using the very same row/full-circle class chart as the
intrinsic reconstruction. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N d : ℕ}

theorem compactPortProperAt_stateClassEquiv (σ : B → FramedShape) (κ : B → Fin 3)
    (next : B → B)
    {X Y : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N} (h : X = Y)
    (g : WriterCircleClass σ κ next Y → Fin d) :
    CompactPortProperAt σ κ Y.length next Y.raw g ↔
      CompactPortProperAt σ κ X.length next X.raw
        (fun z => g (writerStateCircleClassEquiv σ κ next h z)) := by
  cases h
  rfl

private theorem properSplitAfterEquiv {A₀ A₁ T Z : Type}
    (E₀ : A₀ ≃ A₁) (E₁ : A₁ ≃ T ⊕ Fin 2)
    (P₀ : (A₀ → Z) → Prop) (P₁ : (A₁ → Z) → Prop) (P : (T → Z) → Prop)
    (hstate : ∀ g, P₁ g ↔ P₀ (fun z => g (E₀ z)))
    (hsplit : ∀ old fresh, P₁ (fun z => Sum.elim old fresh (E₁ z)) ↔
      P old ∧ Function.Injective fresh) (old : T → Z) (fresh : Fin 2 → Z) :
    P₀ (fun z => Sum.elim old fresh ((E₀.trans E₁) z)) ↔ P old ∧ Function.Injective fresh :=
  (hstate _).symm.trans (hsplit old fresh)

private theorem properWriter_distinct_eq (σ : B → FramedShape) (κ : B → Fin 3)
    (next : B → B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (h : X.DistinctAt i) :
    unitWriterCircleQuotientEquiv σ κ next X i π =
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_distinct i π X h)).trans
        (distinctWriterCircleQuotientEquiv σ κ X i h π next) := by
  unfold unitWriterCircleQuotientEquiv
  exact dite_eq_left h

private theorem properWriter_open_eq (σ : B → FramedShape) (κ : B → Fin 3)
    (next : B → B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (hs : X.source i = X.target i) :
    unitWriterCircleQuotientEquiv σ κ next X i π =
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_same i π X hs)).trans
        (openWriterCircleQuotientEquiv σ κ X i hs π next) := by
  unfold unitWriterCircleQuotientEquiv
  exact dite_eq_right (show ¬ X.DistinctAt i from fun h => h hs)

 theorem unitWriter_compact_port_proper_split (σ : B → FramedShape) (κ : B → Fin 3)
    (next : B → B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (old : WriterCircleClass σ κ next X → Fin d) (fresh : Fin 2 → Fin d) :
    CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw
      (fun z => Sum.elim old fresh (unitWriterCircleQuotientEquiv σ κ next X i π z)) ↔
      CompactPortProperAt σ κ X.length next X.raw old ∧ Function.Injective fresh := by
  by_cases h : X.DistinctAt i
  · rw [properWriter_distinct_eq σ κ next X i π h]
    exact properSplitAfterEquiv
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_distinct i π X h))
      (distinctWriterCircleQuotientEquiv σ κ X i h π next)
      (fun f => CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw f)
      (fun f => CompactPortProperAt σ κ (distinctWrite X i h π).length next (distinctWrite X i h π).raw f)
      (fun f => CompactPortProperAt σ κ X.length next X.raw f)
      (fun g => compactPortProperAt_stateClassEquiv σ κ next (unitEquiv_apply_distinct i π X h) g)
      (fun a b => distinctWriter_compact_port_proper_split σ κ X i h π next a b)
      old fresh
  · rw [properWriter_open_eq σ κ next X i π (not_not.mp h)]
    exact properSplitAfterEquiv
      (writerStateCircleClassEquiv σ κ next (unitEquiv_apply_same i π X (not_not.mp h)))
      (openWriterCircleQuotientEquiv σ κ X i (not_not.mp h) π next)
      (fun f => CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw f)
      (fun f => CompactPortProperAt σ κ (writeOpen X i (not_not.mp h) π).length next (writeOpen X i (not_not.mp h) π).raw f)
      (fun f => CompactPortProperAt σ κ X.length next X.raw f)
      (fun g => compactPortProperAt_stateClassEquiv σ κ next (unitEquiv_apply_same i π X (not_not.mp h)) g)
      (fun a b => openWriter_compact_port_proper_split σ κ X i (not_not.mp h) π next a b)
      old fresh

 theorem unitWriter_compact_port_proper_iff (σ : B → FramedShape) (κ : B → Fin 3)
    (next : B → B)
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (i : Fin N) (π : Equiv.Perm (Fin 2))
    (g : WriterCircleClass σ κ next (unitWritten X i π) → Fin d) :
    CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw g ↔
      CompactPortProperAt σ κ X.length next X.raw
        (fun q => g ((unitWriterCircleQuotientEquiv σ κ next X i π).symm (.inl q))) ∧
      Function.Injective (fun u : Fin 2 =>
        g ((unitWriterCircleQuotientEquiv σ κ next X i π).symm (.inr u))) := by
  let E := unitWriterCircleQuotientEquiv σ κ next X i π
  let old := fun q => g (E.symm (.inl q))
  let fresh := fun u => g (E.symm (.inr u))
  have he (w : WriterCircleClass σ κ next X ⊕ Fin 2) :
      Sum.elim old fresh w = g (E.symm w) := by cases w <;> rfl
  have hg : (fun z => Sum.elim old fresh (E z)) = g := by
    funext z
    rw [he,Equiv.symm_apply_apply]
  have hp := unitWriter_compact_port_proper_split σ κ next X i π old fresh
  change CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw
    (fun z => Sum.elim old fresh (E z)) ↔ _ at hp
  rw [hg] at hp
  exact hp
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `global_witness_extension` -/

section

/-! One genuine writer extends the entire coherent global witness,
including its literal primary cells and full numerical properness law. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)
  (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (i : Fin N) (π : Equiv.Perm (Fin 2)) (W : GlobalCleanWitness σ κ next t X)

 theorem globalCleanExtendCircleClass_symm_terminal (q : WriterCircleClass σ κ next t) :
    (globalCleanExtendCircleClass σ κ next t X i π W).symm (.inl q) =
      (unitWriterCircleQuotientEquiv σ κ next X i π).symm
        (.inl (W.circleClass.symm (.inl q))) := by
  apply (globalCleanExtendCircleClass σ κ next t X i π W).injective
  rw [Equiv.apply_symm_apply,globalCleanExtendCircleClass_apply,Equiv.apply_symm_apply,
    Sum.map_inl,Equiv.apply_symm_apply,writerCoordinateSumEquiv_terminal]

 theorem globalCleanExtendCircleClass_symm_old (z : IntrinsicUnit X) (u : Fin 2) :
    (globalCleanExtendCircleClass σ κ next t X i π W).symm (.inr (writeOldUnit X i π z,u)) =
      (unitWriterCircleQuotientEquiv σ κ next X i π).symm
        (.inl (W.circleClass.symm (.inr (z,u)))) := by
  apply (globalCleanExtendCircleClass σ κ next t X i π W).injective
  rw [Equiv.apply_symm_apply,globalCleanExtendCircleClass_apply,Equiv.apply_symm_apply,
    Sum.map_inl,Equiv.apply_symm_apply,writerCoordinateSumEquiv_old]

 theorem globalCleanExtendCircleClass_symm_fresh (u : Fin 2) :
    (globalCleanExtendCircleClass σ κ next t X i π W).symm (.inr (writeNewUnit X i π,u)) =
      (unitWriterCircleQuotientEquiv σ κ next X i π).symm (.inr u) := by
  apply (globalCleanExtendCircleClass σ κ next t X i π W).injective
  rw [Equiv.apply_symm_apply,globalCleanExtendCircleClass_apply,Equiv.apply_symm_apply,
    Sum.map_inr,writerCoordinateSumEquiv_fresh]; rfl

 theorem globalCleanExtend_row_primary (z : IntrinsicUnit (unitWritten X i π)) :
    globalCleanExtendRowPhysical σ κ next t X i π W (.inr (z,0)) =
      unitRow (unitWritten X i π) z := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendRowPhysical_old,W.row_primary,unitRow_writtenOld]
  · rw [globalCleanExtendRowPhysical_fresh,unitRow_writtenNew]

 theorem globalCleanExtend_circle_primary (z : IntrinsicUnit (unitWritten X i π)) (u : Fin 2) :
    globalCleanExtendCirclePhysical σ κ next t X i π W (.inr (z,(0,u))) =
      unitCircle σ κ (unitWritten X i π) z u := by
  rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
  · rw [globalCleanExtendCirclePhysical_old,W.circle_primary,unitCircle_writtenOld]
  · rw [globalCleanExtendCirclePhysical_fresh,writerNormalizedFreshPhysicalCircle_primary,
      unitCircle_writtenNew]

 theorem globalCleanExtend_compactProper (d : ℕ)
    (g : WriterCircleClass σ κ next (unitWritten X i π) → Fin d) :
    CompactPortProperAt σ κ (unitWritten X i π).length next (unitWritten X i π).raw g ↔
      CompactPortProperAt σ κ t.length next t.raw
        (fun q => g ((globalCleanExtendCircleClass σ κ next t X i π W).symm (.inl q))) ∧
      ∀ z : IntrinsicUnit (unitWritten X i π), Function.Injective (fun u : Fin 2 =>
        g ((globalCleanExtendCircleClass σ κ next t X i π W).symm (.inr (z,u)))) := by
  have hlocal := unitWriter_compact_port_proper_iff σ κ next X i π g
  have hW := W.compactProper d
    (fun q => g ((unitWriterCircleQuotientEquiv σ κ next X i π).symm (.inl q)))
  rw [hW] at hlocal
  constructor
  · intro h
    obtain ⟨⟨ht,ho⟩,hn⟩ := hlocal.mp h
    refine ⟨?_,?_⟩
    · simpa only [globalCleanExtendCircleClass_symm_terminal] using ht
    · intro z
      rcases writeUnit_cases X i π z with ⟨w,rfl⟩ | rfl
      · simpa only [globalCleanExtendCircleClass_symm_old] using ho w
      · simpa only [globalCleanExtendCircleClass_symm_fresh] using hn
  · rintro ⟨ht,hf⟩
    apply hlocal.mpr
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [globalCleanExtendCircleClass_symm_terminal] using ht
    · intro z
      simpa only [globalCleanExtendCircleClass_symm_old] using hf (writeOldUnit X i π z)
    · simpa only [globalCleanExtendCircleClass_symm_fresh] using hf (writeNewUnit X i π)

noncomputable def globalCleanWitnessExtend : GlobalCleanWitness σ κ next t (unitWritten X i π) where
  rowClass := globalCleanExtendRowClass σ κ next t X i π W
  circleClass := globalCleanExtendCircleClass σ κ next t X i π W
  rowPhysical := globalCleanExtendRowPhysical σ κ next t X i π W
  circlePhysical := globalCleanExtendCirclePhysical σ κ next t X i π W
  row_mk_old := globalCleanExtend_row_mk_old σ κ next t X i π W
  row_mk_fresh := globalCleanExtend_row_mk_fresh σ κ next t X i π W
  circle_mk_old := globalCleanExtend_circle_mk_old σ κ next t X i π W
  circle_mk_fresh := globalCleanExtend_circle_mk_fresh σ κ next t X i π W
  row_copy_old := globalCleanExtend_row_copy_old σ κ next t X i π W
  row_copy_fresh := globalCleanExtend_row_copy_fresh σ κ next t X i π W
  circle_copy_old := globalCleanExtend_circle_copy_old σ κ next t X i π W
  circle_copy_fresh := globalCleanExtend_circle_copy_fresh σ κ next t X i π W
  row_primary := globalCleanExtend_row_primary σ κ next t X i π W
  circle_primary := globalCleanExtend_circle_primary σ κ next t X i π W
  compactProper := globalCleanExtend_compactProper σ κ next t X i π W
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `terminal_global_witness` -/

section

/-! The actual canonical strip relation supplies one coherent global
witness. Every chart and every numerical/coherence law is projected from
that same output, after the complete finite induction has been proved. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N : ℕ}
variable (σ : B → FramedShape) (κ : B → Fin 3) (next : B → B)

theorem globalCleanWitness_nonempty_of_relation
    {t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N}
    {letters : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=retainedDegree σ κ) (α:=retainedAttachment σ) (N:=N)).Relation t letters X) :
    Nonempty (GlobalCleanWitness σ κ next t X) := by
  induction h with
  | nil hz => exact ⟨globalCleanWitnessNil σ κ next _ hz⟩
  | cons i π L a h hb ih =>
    rcases ih with ⟨W⟩
    exact ⟨globalCleanWitnessExtend σ κ next _ a.val i π W⟩

theorem cleanStreamEquiv_actual_relation
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :
    (cleanStripSystem (r:=retainedDegree σ κ) (α:=retainedAttachment σ) (N:=N)).Relation
      (cleanStreamEquiv X).1.val (cleanStreamEquiv X).2 X :=
  (cleanStripSystem (r:=retainedDegree σ κ) (α:=retainedAttachment σ) (N:=N)).encodeEquiv_relation X

noncomputable def terminalGlobalWitness
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :
    GlobalCleanWitness σ κ next (cleanStreamEquiv X).1.val X :=
  Classical.choice (globalCleanWitness_nonempty_of_relation σ κ next
    (cleanStreamEquiv_actual_relation σ κ X))

noncomputable def terminalRowQuotientEquiv
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  (terminalGlobalWitness σ κ next X).rowClass
noncomputable def terminalCircleQuotientEquiv
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  (terminalGlobalWitness σ κ next X).circleClass
noncomputable def terminalRowPhysicalEquiv
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  (terminalGlobalWitness σ κ next X).rowPhysical
noncomputable def terminalCirclePhysicalEquiv
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) :=
  (terminalGlobalWitness σ κ next X).circlePhysical

 theorem terminalRowQuotientEquiv_mk_unit
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (z : IntrinsicUnit X) :
    terminalRowQuotientEquiv σ κ next X (Quotient.mk _ (unitRow X z)) = .inr z := by
  have h := (terminalGlobalWitness σ κ next X).row_mk_fresh z 0
  rw [(terminalGlobalWitness σ κ next X).row_primary] at h
  exact h

 theorem terminalCircleQuotientEquiv_mk_unit
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (z : IntrinsicUnit X) (u : Fin 2) :
    terminalCircleQuotientEquiv σ κ next X (Quotient.mk _ (unitCircle σ κ X z u)) = .inr (z,u) := by
  have h := (terminalGlobalWitness σ κ next X).circle_mk_fresh z 0 u
  rw [(terminalGlobalWitness σ κ next X).circle_primary] at h
  exact h

 theorem terminalCircleQuotientEquiv_compact_proper_iff
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (d : ℕ)
    (g : WriterCircleClass σ κ next X → Fin d) :
    CompactPortProperAt σ κ X.length next X.raw g ↔
      CompactPortProperAt σ κ (cleanStreamEquiv X).1.val.length next
        (cleanStreamEquiv X).1.val.raw
        (fun q => g ((terminalCircleQuotientEquiv σ κ next X).symm (.inl q))) ∧
      ∀ z : IntrinsicUnit X, Function.Injective (fun u : Fin 2 =>
        g ((terminalCircleQuotientEquiv σ κ next X).symm (.inr (z,u)))) :=
  (terminalGlobalWitness σ κ next X).compactProper d g
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
