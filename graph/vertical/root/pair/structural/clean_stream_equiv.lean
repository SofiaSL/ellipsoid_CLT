import graph.vertical.root.pair.open.clean_compact_port_transport
import graph.vertical.root.pair.source.partial_collision
import graph.multi.walk.clean.unit_equiv
import graph.vertical.root.pair.clean.source
import graph.multi.walk.clean.full_signed_family

/-!
# Clean stream equiv

This module collects the following parts, each in its own section:

- `state_transport`: Exact protected structural-domain transport through raw/length presentations and source-loop exclusion for every genuine intrinsic unit. No numerical dimension, history or extra field is added to the 
- `unit_invariant`: The actual intrinsic clean unit preserves and reflects the genuine original structural source domain. The ordinary OPEN branch is allowed; a source-walk OPEN branch is impossible by protected source-r
- `clean_stream_equiv`: The complete intrinsic clean-stream equivalence restricts to the genuine original structural source domain. Every terminal and every external FinN stream remains actual; no numerical independence foll
-/

/-! ## `state_transport` -/

section

/-! Exact protected structural-domain transport through raw/length
presentations and source-loop exclusion for every genuine intrinsic unit.
No numerical dimension, history or extra field is added to the State. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem structurallyAdmissibleAt_lengthCast_iff (σ : B→ FramedShape) (κ : B→ Fin 3)
    {L K : B⊕B→ℕ} (h : L=K) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L) :
    StructurallyAdmissibleAt σ κ K next (rawLengthCast (retainedDegree σ κ) h P) ↔
      StructurallyAdmissibleAt σ κ L next P := by
  cases h
  rfl

 omit [Fintype B] in
 theorem structurallyAdmissibleAt_rawEq_iff (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B)
    {P Q : MultiWalkSource.RawPairing (retainedDegree σ κ) L} (h : P=Q) :
    StructurallyAdmissibleAt σ κ L next Q ↔ StructurallyAdmissibleAt σ κ L next P := by
  cases h
  rfl

 omit [Fintype B] in
 theorem structurallyAdmissibleAt_sourceRow_injective (σ : B→ FramedShape) (κ : B→ Fin 3)
    (L : B⊕B→ℕ) (next : B→ B) (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) (b : B) :
    Function.Injective (fun v : Fin (L (.inr b)+1)=>Quotient.mk
      (MultiWalkSource.rowSetoid (retainedDegree σ κ) (retainedAttachment σ) L P) (.inr ⟨.inr b,v⟩)) := by
  intro v w he
  have hh : (some (Sum.inl v) : SourceRowMarker (σ b) (L (.inr b)))=some (.inl w):=
    h.1 b he
  exact Sum.inl.inj (Option.some.inj hh)

 omit [Fintype B] in

 omit [Fintype B] in
 theorem structurallyAdmissibleAt_source_cleanPartner_by_copy_impossible
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (next : B→ B)
    (P : MultiWalkSource.RawPairing (retainedDegree σ κ) L)
    (h : StructurallyAdmissibleAt σ κ L next P) (b : B) (a c : MultiWalkSource.Edge L)
    (ha : a.1=.inr b) (hc : c.1=.inr b) :
    ¬MultiWalkSource.CleanPartner (retainedDegree σ κ) L P a c := by
  rcases a with ⟨j,e⟩
  rcases c with ⟨k,f⟩
  change j=.inr b at ha
  change k=.inr b at hc
  subst j
  subst k
  exact cleanPartner_sourceWalk_false σ κ L next P h b e f

 theorem structural_state_source_loop_impossible
    (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
    (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (h : StructurallyAdmissibleAt σ κ X.length next X.raw) (i : Fin N) (b : B)
    (hs : X.source i=.inr b) (ht : X.target i=.inr b) : False := by
  apply structurallyAdmissibleAt_source_cleanPartner_by_copy_impossible σ κ X.length next X.raw h b
    (X.last i).val (X.mate i).val ((last_source X i).trans hs) ((mate_target X i).trans ht)
  exact cleanMate_relation (retainedDegree σ κ) X.length X.raw (X.last i)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `unit_invariant` -/

section

/-! The actual intrinsic clean unit preserves and reflects the genuine
original structural source domain. The ordinary OPEN branch is allowed;
a source-walk OPEN branch is impossible by protected source-row injection.
The State retains only its existing raw data, labels and row domain. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem open_inserted_structural_iff_of_non_source {n : ℕ}
    (σ : B→ FramedShape) (κ : B→ Fin 3) (L : B⊕B→ℕ) (b : B⊕B)
    (hb : ∀a,b≠Sum.inr a) (next : B→ B) (A : FiniteOpenDoubleGap.Boundary n)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A P) :
    StructurallyAdmissibleAt σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength L b (n+2)) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (MultiWalkSource.OpenClean.retainedDegree (retainedDegree σ κ) L b) A.layout A.side π P)) ↔
    StructurallyAdmissibleAt σ κ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength L b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv (retainedDegree σ κ) L b n P) := by
  cases b with
  | inl b=>exact OpenCircles.inserted_ordinary_structurallyAdmissibleAt_iff σ κ L b next A π P hP
  | inr b=>exact False.elim (hb b rfl)

variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "State" => RawCleanUnitState r₀ α₀ N

 theorem distinctWrite_structurallyAdmissibleAt_iff
    (X : State) (i : Fin N) (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) :
    StructurallyAdmissibleAt σ κ (distinctWrite X i hne π).length next (distinctWrite X i hne π).raw ↔
      StructurallyAdmissibleAt σ κ X.length next X.raw := by
  let b:=distinctSource X i
  let c:=distinctTarget X i
  let hbc:=distinctCopies_ne X i hne
  let e:=distinctSourceEdge X i
  let f:=distinctTargetEdge X i
  let side:=distinctBaseSide X i hne
  let P:=distinctStationaryRaw X i hne
  have h:=SelectedCircles.inserted_structurallyAdmissibleAt_iff σ κ X.length b c hbc next e f side π P
    (distinctBase_crossMates X i hne)
  have hl : StructurallyAdmissibleAt σ κ (distinctBaseLength X i) next (distinctBaseRaw X i hne) ↔
      StructurallyAdmissibleAt σ κ X.length next X.raw := by
    rw [distinctBaseRaw_eq]
    exact structurallyAdmissibleAt_lengthCast_iff σ κ (distinctBaseLength_eq X i).symm next X.raw
  have hr : distinctWriteRaw X i hne π=
      MultiWalkSource.TwoWalk.rawPairingEquiv r₀ X.length b c hbc (X.length b+1) (X.length c+1)
        (StationaryTwoWalkSource.rawInsert (MultiWalkSource.TwoWalk.retainedDegree r₀ X.length b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) := by
    unfold distinctWriteRaw MultiWalkSource.TwoWalk.rawInsert distinctBaseRaw
    rw [Equiv.symm_apply_apply]
  change StructurallyAdmissibleAt σ κ (distinctWriteLength X i) next (distinctWriteRaw X i hne π) ↔_
  rw [hr]
  exact h.trans hl

 theorem writeOpen_structurallyAdmissibleAt_iff_of_non_source
    (X : State) (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
    (ho : ∀a,openWriterCopy X i≠Sum.inr a) :
    StructurallyAdmissibleAt σ κ (writeOpen X i hs π).length next (writeOpen X i hs π).raw ↔
      StructurallyAdmissibleAt σ κ X.length next X.raw := by
  let b:=openWriterCopy X i
  let n:=X.length b
  let A : FiniteOpenDoubleGap.Boundary n:=
    cleanActiveOpenWriterBoundary r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs)
  let P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree r₀ X.length b) n:=
    cleanActiveOpenWriterRaw r₀ α₀ X.length X.raw X.labels i
  have hp : StationaryGramSource.OpenClean.CrossMates
      (MultiWalkSource.OpenClean.retainedDegree r₀ X.length b) A P:=
    cleanActiveOpenWriter_crossing r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs)
  have h:=open_inserted_structural_iff_of_non_source σ κ X.length b ho next A π P hp
  have hr0 : rawLengthCast r₀ (setLength_current X.length b) X.raw=
      MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P:=
    cleanActiveOpenWriterRaw_eq r₀ α₀ X.length X.raw X.labels i
  have hl : StructurallyAdmissibleAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P) ↔
        StructurallyAdmissibleAt σ κ X.length next X.raw := by
    rw [←hr0]
    exact structurallyAdmissibleAt_lengthCast_iff σ κ (setLength_current X.length b) next X.raw
  have hr : (writeOpen X i hs π).raw=
      MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (MultiWalkSource.OpenClean.retainedDegree r₀ X.length b) A.layout A.side π P) := by
    change MultiWalkSource.OpenClean.rawInsert r₀ X.length b A.layout A.side π
      (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P)=_
    unfold MultiWalkSource.OpenClean.rawInsert
    rw [Equiv.symm_apply_apply]
  change StructurallyAdmissibleAt σ κ
    (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (n+2)) next
      (writeOpen X i hs π).raw ↔_
  rw [hr]
  exact h.trans hl

 theorem writeOpen_structurallyAdmissibleAt_iff
    (X : State) (i : Fin N) (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2)) :
    StructurallyAdmissibleAt σ κ (writeOpen X i hs π).length next (writeOpen X i hs π).raw ↔
      StructurallyAdmissibleAt σ κ X.length next X.raw := by
  by_cases ho : ∀a,openWriterCopy X i≠Sum.inr a
  · exact writeOpen_structurallyAdmissibleAt_iff_of_non_source σ κ next X i hs π ho
  · push Not at ho
    obtain ⟨a,ha⟩:=ho
    have hb : (X.last i).val.1=Sum.inr a:=ha
    have hs' : X.source i=Sum.inr a:=(last_source X i).symm.trans hb
    have ht' : X.target i=Sum.inr a:=hs.symm.trans hs'
    constructor
    · intro h
      exact False.elim (structural_state_source_loop_impossible σ κ next (writeOpen X i hs π) h i a
        ((writeOpen_source X i hs π i).trans hs') ((writeOpen_target X i hs π i).trans ht'))
    · intro h
      exact False.elim (structural_state_source_loop_impossible σ κ next X h i a hs' ht')

 theorem unitEquiv_structurallyAdmissibleAt_iff
    (X : State) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    StructurallyAdmissibleAt σ κ ((unitEquiv i) (π,X)).val.length next ((unitEquiv i) (π,X)).val.raw ↔
      StructurallyAdmissibleAt σ κ X.length next X.raw := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    change StructurallyAdmissibleAt σ κ (distinctWrite X i h π).length next (distinctWrite X i h π).raw ↔_
    exact distinctWrite_structurallyAdmissibleAt_iff σ κ next X i h π
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    change StructurallyAdmissibleAt σ κ (writeOpen X i hs π).length next (writeOpen X i hs π).raw ↔_
    exact writeOpen_structurallyAdmissibleAt_iff σ κ next X i hs π
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `clean_stream_equiv` -/

section

/-! The complete intrinsic clean-stream equivalence restricts to the
genuine original structural source domain. Every terminal and every
external FinN stream remains actual; no numerical independence follows. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "State" => RawCleanUnitState r₀ α₀ N

 theorem cleanStreamEquiv_structurallyAdmissibleAt_iff (X : State) :
    StructurallyAdmissibleAt σ κ X.length next X.raw ↔
      StructurallyAdmissibleAt σ κ (cleanStreamEquiv X).1.val.length next (cleanStreamEquiv X).1.val.raw := by
  let f : State→ Prop:=fun Y=>StructurallyAdmissibleAt σ κ Y.length next Y.raw
  have he:=(cleanStripSystem (r:=r₀) (α:=α₀) (N:=N)).encodeEquiv_invariant f
    (fun i π a=>propext (unitEquiv_structurallyAdmissibleAt_iff σ κ next a.val i π)) X
  change f X=f (cleanStreamEquiv X).1.val at he
  change f X↔f (cleanStreamEquiv X).1.val
  exact ⟨Eq.mp he,Eq.mpr he⟩

private noncomputable def structuralCodeProduct :
    {c : ({Y : State // ∀i,Y.units i=0}×(Fin N→ List (Equiv.Perm (Fin 2)))) //
      StructurallyAdmissibleAt σ κ c.1.val.length next c.1.val.raw}≃
    ({Y : State // (∀i,Y.units i=0) ∧StructurallyAdmissibleAt σ κ Y.length next Y.raw}×
      (Fin N→ List (Equiv.Perm (Fin 2)))) where
  toFun:=fun c=>(⟨c.val.1.val,c.val.1.property,c.property⟩,c.val.2)
  invFun:=fun c=>⟨(⟨c.1.val,c.1.property.1⟩,c.2),c.1.property.2⟩
  left_inv:=by
    intro c
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv:=by
    intro c
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl

noncomputable def structuralCleanStreamEquiv :
    {X : State // StructurallyAdmissibleAt σ κ X.length next X.raw}≃
      ({t : State // (∀i,t.units i=0) ∧StructurallyAdmissibleAt σ κ t.length next t.raw}×
        (Fin N→ List (Equiv.Perm (Fin 2)))):=
  (Equiv.subtypeEquiv (cleanStreamEquiv (r:=r₀) (α:=α₀) (N:=N))
    (cleanStreamEquiv_structurallyAdmissibleAt_iff σ κ next)).trans (structuralCodeProduct σ κ next)

 theorem structuralCleanStreamEquiv_units
    (X : {X : State // StructurallyAdmissibleAt σ κ X.length next X.raw}) (i : Fin N) :
    X.val.units i=((structuralCleanStreamEquiv σ κ next X).2 i).length:=
  cleanStreamEquiv_units X.val i

 theorem structuralCleanStreamEquiv_source
    (X : {X : State // StructurallyAdmissibleAt σ κ X.length next X.raw}) (i : Fin N) :
    X.val.source i=(structuralCleanStreamEquiv σ κ next X).1.val.source i:=
  cleanStreamEquiv_source X.val i

 theorem structuralCleanStreamEquiv_target
    (X : {X : State // StructurallyAdmissibleAt σ κ X.length next X.raw}) (i : Fin N) :
    X.val.target i=(structuralCleanStreamEquiv σ κ next X).1.val.target i:=
  cleanStreamEquiv_target X.val i
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
