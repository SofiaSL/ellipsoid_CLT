import graph.vertical.root.pair.stationary.singleton_raw
import graph.offdiag.schur.leading
import graph.vertical.root.pair.boundary_singleton_no_leading
import graph.vertical.root.pair.clean.terminal_source_resources
import graph.vertical.root.pair.structural.clean_stream_equiv

/-!
# No leading unit invariant

This module collects the following parts, each in its own section:

- `interior_singleton_selected_no_leading`: Actual selected-copy NoLeading is invariant under interior singleton subdivision. The containing interval is supplied by the checked literal stationary singleton parser; all source and trace factors r
- `interior_singleton_no_leading`: Full actual NoLeading reflection for one interior singleton. Other copies retain their original intervals literally. The selected containing branch uses the genuine stationary ordered-fresh parser.
- `no_leading_unit_invariant`: Actual State-facing no-leading preservation for both genuine clean unit branches. Source/circle properness is derived from the original structural certificate; no oracle field or extra State data is i
-/

/-! ## `interior_singleton_selected_no_leading` -/

section

/-! Actual selected-copy NoLeading is invariant under interior singleton
subdivision. The containing interval is supplied by the checked literal
stationary singleton parser; all source and trace factors remain actual. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other)
variable {B : Type} [Fintype B]

abbrev CopyNoLeading (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B) {l : B→ℕ}
    {P : RawPairing τ k l} {d m : ℕ} (X : SameRawNumericLabels τ k l next P d m) (b : B) : Prop :=
  ∀J : FreeInterval.LinearSite l,J.1=b→¬FreeLinearInterval.LeadingAt τ k next P X J

omit [Fintype B] in
noncomputable def numericLabelsLengthEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) (P : RawPairing τ k l) {d m : ℕ} :
    SameRawNumericLabels τ k l next P d m≃
      SameRawNumericLabels τ k L next (rawLengthEquiv τ k h P) d m := by
  cases h
  exact Equiv.refl _

 omit [Fintype B] in
 theorem copyNoLeading_length_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l L : B→ℕ} (h : l=L) (P : RawPairing τ k l) {d m : ℕ}
    (X : SameRawNumericLabels τ k l next P d m) (b : B) :
    CopyNoLeading τ k next (numericLabelsLengthEquiv τ k next h P X) b↔CopyNoLeading τ k next X b := by
  cases h
  rfl

 omit [Fintype B] in
 theorem copyNoLeading_raw_eq (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B) {l : B→ℕ}
    {P Q : RawPairing τ k l} (h : P=Q) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m) (Y : SameRawNumericLabels τ k l next Q d' m') (b : B) :
    CopyNoLeading τ k next X b↔CopyNoLeading τ k next Y b := by
  cases h
  rfl

 omit [Fintype B] in
 theorem singletonSelected_normalized_noLeading_iff (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (n : ℕ) (next : B→ B)
    (e : Fin n) (π : Equiv.Perm (Fin 2)) (Q : RawPairing τ k (setLength l b n))
    {d m d' m' : ℕ} (X : SameRawNumericLabels τ k (setLength l b n) next Q d m)
    (Y : SameRawNumericLabels τ k (FreeSqueeze.growLength (setLength l b n) b) next
      (FreeSqueeze.rawInsert τ k (setLength l b n) b (singletonChartEdge l b e) π Q) d' m') :
    CopyNoLeading τ k next Y b↔CopyNoLeading τ k next X b := by
  obtain ⟨P,rfl⟩:=(rawPairingEquiv τ k l b n).surjective Q
  let L:=singletonChartLength l b n
  let A:=FreeSqueeze.rawInsert τ k (setLength l b n) b (singletonChartEdge l b e) π
    (rawPairingEquiv τ k l b n P)
  let Ycast:=numericLabelsLengthEquiv τ k next L A Y
  have hr:=singletonRawSquare τ k l b e π P
  let Z : SameRawNumericLabels τ k (setLength l b (n+1)) next
      (rawPairingEquiv τ k l b (n+1)
        (StationaryGramSource.singletonRawInsert (retainedDegree τ k l b) e π P)) d' m' := hr ▸ Ycast
  exact (copyNoLeading_length_iff τ k next L A Y b).symm.trans
    ((copyNoLeading_raw_eq τ k next hr Ycast Z b).trans
      ((noLeading_selected_iff τ k l b (n+1) next _ Z).trans
        ((StationaryGramSource.LeadingInterval.singletonRawInsert_noLeading_iff
          (retainedDegree τ k l b) (retainedFactorCircle τ l b) (retainedTraceSetoid τ l b next)
          e π P (gramProper_of_actual_labels τ k l b n next P X)
          (gramProper_of_actual_labels τ k l b (n+1) next _ Z)).trans
            (noLeading_selected_iff τ k l b n next P X).symm)))

 omit [Fintype B] in

 omit [Fintype B] in
 theorem singletonSelected_noLeading_iff (τ : B→ FramedShape) (k : B→ Fin 3)
    (l : B→ℕ) (b : B) (next : B→ B) (e : Fin (l b)) (π : Equiv.Perm (Fin 2))
    (P : RawPairing τ k l) {d m d' m' : ℕ} (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (FreeSqueeze.growLength l b) next
      (FreeSqueeze.rawInsert τ k l b e π P) d' m') :
    CopyNoLeading τ k next Y b↔CopyNoLeading τ k next X b := by
  have H : ∀(e' : Fin (setLength l b (l b) b)) (π' : Equiv.Perm (Fin 2))
      (Q : RawPairing τ k (setLength l b (l b))) {d₀ m₀ d₁ m₁ : ℕ}
      (X₀ : SameRawNumericLabels τ k (setLength l b (l b)) next Q d₀ m₀)
      (Y₀ : SameRawNumericLabels τ k (FreeSqueeze.growLength (setLength l b (l b)) b) next
        (FreeSqueeze.rawInsert τ k (setLength l b (l b)) b e' π' Q) d₁ m₁),
      CopyNoLeading τ k next Y₀ b↔CopyNoLeading τ k next X₀ b :=by
    intro e' π' Q d₀ m₀ d₁ m₁ X₀
    let e₀ : Fin (l b):=⟨e'.val,by simpa only [setLength_same] using e'.isLt⟩
    have he : singletonChartEdge l b e₀=e':=Fin.ext rfl
    have H₀:=singletonSelected_normalized_noLeading_iff τ k l b (l b) next e₀ π' Q (d':=d₁) (m':=m₁) X₀
    rw [he] at H₀
    exact H₀
  rw [EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary.setLength_restore] at H
  exact H e π P X Y

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Stationary

end

/-! ## `interior_singleton_no_leading` -/

section

/-! Full actual NoLeading reflection for one interior singleton.
Other copies retain their original intervals literally. The selected
containing branch uses the genuine stationary ordered-fresh parser. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram
variable {B : Type} [Fintype B]
namespace FreeSqueeze
open FreeInterval FreeLinearInterval

 omit [Fintype B] in
 theorem otherSingletonSite_slot (τ : B→ FramedShape) (k : B→ Fin 3) {l : B→ℕ}
    (I : LinearSite l) (b : B) (hc : I.1 ≠ b) (i : Fin (l b)) (π : Equiv.Perm (Fin 2))
    (z : GramWickSlot (FreeBoundary.retainedSite I b).length) :
    slot τ k (FreeBoundary.retainedSite I b) z=
      singletonOldSlots τ k l b i π
        (slot τ k I (gramWickSlotLengthCast (FreeBoundary.retainedSite_length I b) z)) := by
  let hL:=FreeBoundary.retainedSite_length I b
  let w:=gramWickSlotLengthCast hL z
  change singletonGramSlot τ k (growLength l b) I.1
      (edge (FreeBoundary.retainedSite I b) z.1.1) z.1.2=
    singletonOldSlots τ k l b i π (singletonGramSlot τ k l I.1 (edge I w.1.1) w.1.2)
  rw [singletonOldSlots_other_gram τ k l b i π I.1 hc]
  have heq : edge (FreeBoundary.retainedSite I b) z.1.1=
      retainedEdge l b i I.1 (edge I w.1.1) := by
    apply Fin.ext
    have hw:=gramWickSlotLengthCast_edge_val hL z
    change I.start+(if I.1=b then 1 else 0)+z.1.1.val=
      (if I.1=b ∧ i.val+1 ≤ I.start+w.1.1.val
        then I.start+w.1.1.val+1 else I.start+w.1.1.val)
    simp only [hc,false_and,ite_false,Nat.add_zero]
    exact congrArg (I.start+·) hw.symm
  exact congrArg₂ (singletonGramSlot τ k (growLength l b) I.1) heq
    (gramWickSlotLengthCast_port hL z).symm

set_option maxHeartbeats 400000 in
 omit [Fintype B] in
 theorem otherSingletonSite_leading_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    {l : B→ℕ} (I : LinearSite l) (b : B) (hc : I.1 ≠ b) (i : Fin (l b))
    (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l) {d m d' m' : ℕ}
    (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d' m') :
    LeadingAt τ k next (rawInsert τ k l b i π P) Y (FreeBoundary.retainedSite I b)↔
      LeadingAt τ k next P X I := by
  let Q : RawPairing τ k (growLength l b):=rawInsert τ k l b i π P
  let J : LinearSite (growLength l b):=FreeBoundary.retainedSite I b
  let H : GlobalSlots (productDegree τ k l)↪GlobalSlots (productDegree τ k (growLength l b)):=
    singletonOldSlots τ k l b i π
  have hs : ∀z,slot τ k J z=H (slot τ k I
      (gramWickSlotLengthCast (FreeBoundary.retainedSite_length I b) z)):=
    otherSingletonSite_slot τ k I b hc i π
  have hm : ∀z,Q.val (H z)=H (P.val z):=singletonOldSlots_mate τ k l b i π P
  exact embedded_leading_iff τ k l (growLength l b) I J P Q H next
    (d:=d) (m:=m) (d':=d') (m':=m') X Y (FreeBoundary.retainedSite_length I b) hs hm

 omit [Fintype B] in
 theorem rawInsert_noLeadingWord_iff (τ : B→ FramedShape) (k : B→ Fin 3) (next : B→ B)
    (l : B→ℕ) (b : B) (i : Fin (l b)) (π : Equiv.Perm (Fin 2)) (P : RawPairing τ k l)
    {d m d' m' : ℕ} (X : SameRawNumericLabels τ k l next P d m)
    (Y : SameRawNumericLabels τ k (growLength l b) next (rawInsert τ k l b i π P) d' m') :
    NoLeadingWord τ k next (⟨rawInsert τ k l b i π P,Y⟩ : ProtectedFreeEar.Word τ k next d' m' _)↔
      NoLeadingWord τ k next (⟨P,X⟩ : ProtectedFreeEar.Word τ k next d m l) := by
  have hs:=Stationary.singletonSelected_noLeading_iff τ k l b next i π P X Y
  constructor
  · intro h I hI
    by_cases hc : I.1=b
    · exact (hs.mp (fun J _=>h J)) I hc hI
    · exact h (FreeBoundary.retainedSite I b)
        ((otherSingletonSite_leading_iff τ k next I b hc i π P X Y).mpr hI)
  · intro h J hJ
    by_cases hc : J.1=b
    · exact (hs.mpr (fun I _=>h I)) J hc hJ
    · let hp : J.1=b→0< J.start:=fun he=>False.elim (hc he)
      let I:=FreeBoundary.compressedSite b J hp
      have hIc : I.1 ≠ b:=hc
      have he : FreeBoundary.retainedSite I b=J:=FreeBoundary.retainedSite_compressed b J hp
      have hJ' : LeadingAt τ k next (rawInsert τ k l b i π P) Y (FreeBoundary.retainedSite I b):=
        he.symm ▸ hJ
      exact h I ((otherSingletonSite_leading_iff τ k next I b hIc i π P X Y).mp hJ')

end FreeSqueeze
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `no_leading_unit_invariant` -/

section

/-! Actual State-facing no-leading preservation for both genuine clean
unit branches. Source/circle properness is derived from the original
structural certificate; no oracle field or extra State data is introduced. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B]
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B) {N : ℕ}
local notation "r₀" => retainedDegree σ κ
local notation "α₀" => retainedAttachment σ
local notation "State" => RawCleanUnitState r₀ α₀ N

 theorem distinctWrite_allNoLeading_iff (X : State) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) :
    AllNoLeading r₀ (distinctWrite X i hne π).length (distinctWrite X i hne π).raw ↔
      AllNoLeading r₀ X.length X.raw := by
  let b:=distinctSource X i
  let c:=distinctTarget X i
  let hbc:=distinctCopies_ne X i hne
  let e:=distinctSourceEdge X i
  let f:=distinctTargetEdge X i
  let side:=distinctBaseSide X i hne
  let P:=distinctStationaryRaw X i hne
  have h:=MultiWalkSource.TwoWalk.clean_allNoLeading_iff r₀ X.length b c hbc e f side π P
    (distinctBase_crossMates X i hne)
  have hl : AllNoLeading r₀ (distinctBaseLength X i) (distinctBaseRaw X i hne) ↔
      AllNoLeading r₀ X.length X.raw := by
    rw [distinctBaseRaw_eq]
    exact allNoLeading_lengthCast_iff r₀ (distinctBaseLength_eq X i).symm X.raw
  have hr : distinctWriteRaw X i hne π=
      MultiWalkSource.TwoWalk.rawPairingEquiv r₀ X.length b c hbc (X.length b+1) (X.length c+1)
        (StationaryTwoWalkSource.rawInsert (MultiWalkSource.TwoWalk.retainedDegree r₀ X.length b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) := by
    unfold distinctWriteRaw MultiWalkSource.TwoWalk.rawInsert distinctBaseRaw
    rw [Equiv.symm_apply_apply]
  change AllNoLeading r₀ (distinctWriteLength X i) (distinctWriteRaw X i hne π)↔_
  rw [hr]
  exact h.trans hl

 theorem writeOpen_allNoLeading_iff (X : State) (i : Fin N)
    (hs : X.source i=X.target i) (π : Equiv.Perm (Fin 2))
    (hx : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    AllNoLeading r₀ (writeOpen X i hs π).length (writeOpen X i hs π).raw ↔
      AllNoLeading r₀ X.length X.raw := by
  let b:=openWriterCopy X i
  let n:=X.length b
  let A : FiniteOpenDoubleGap.Boundary n:=
    cleanActiveOpenWriterBoundary r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs)
  let P : StationaryGramSource.RawPairing (MultiWalkSource.OpenClean.retainedDegree r₀ X.length b) n:=
    cleanActiveOpenWriterRaw r₀ α₀ X.length X.raw X.labels i
  let a:=cleanActiveOpenWriterNormalizedAnchor r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs) 0
  have ha:=cleanActiveOpenWriterNormalizedAnchor_selected r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs) 0
  have hp:=cleanActiveOpenWriter_crossing r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs)
  have hrows:=cleanActiveOpenWriter_rows r₀ α₀ X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows
  have hr0 : rawLengthCast r₀ (setLength_current X.length b) X.raw=
      MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P:=
    cleanActiveOpenWriterRaw_eq r₀ α₀ X.length X.raw X.labels i
  have hlo : StructurallyAdmissibleAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n) next
      (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P) := by
    rw [←hr0]
    exact (structurallyAdmissibleAt_lengthCast_iff σ κ (setLength_current X.length b) next X.raw).mpr hx
  have hup : StructurallyAdmissibleAt σ κ
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (n+2)) next
      (MultiWalkSource.OpenClean.rawInsert r₀ X.length b A.layout A.side π
        (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P)) :=
    (writeOpen_structurallyAdmissibleAt_iff σ κ next X i hs π).mpr hx
  have h:=OpenCircles.clean_allNoLeading_iff σ κ X.length b next A π P hp hrows a ha hlo hup
  have hl : AllNoLeading r₀
      (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P) ↔AllNoLeading r₀ X.length X.raw := by
    rw [←hr0]
    exact allNoLeading_lengthCast_iff r₀ (setLength_current X.length b) X.raw
  change AllNoLeading r₀ (CompressedLiftGram.SchurSourcePhysical.Stationary.setLength X.length b (n+2))
    (MultiWalkSource.OpenClean.rawInsert r₀ X.length b A.layout A.side π
      (MultiWalkSource.OpenClean.rawPairingEquiv r₀ X.length b n P))↔_
  exact h.trans hl

 theorem unitEquiv_allNoLeading_iff (X : State) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (hx : StructurallyAdmissibleAt σ κ X.length next X.raw) :
    AllNoLeading r₀ ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw ↔
      AllNoLeading r₀ X.length X.raw := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    change AllNoLeading r₀ (distinctWrite X i h π).length (distinctWrite X i h π).raw↔_
    exact distinctWrite_allNoLeading_iff σ κ X i h π
  · have hs : X.source i=X.target i:=not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    change AllNoLeading r₀ (writeOpen X i hs π).length (writeOpen X i hs π).raw↔_
    exact writeOpen_allNoLeading_iff σ κ next X i hs π hx

noncomputable def ResidualAdmissibleState (X : State) : Prop:=
  StructurallyAdmissibleAt σ κ X.length next X.raw ∧AllNoLeading r₀ X.length X.raw

 theorem unitEquiv_residualAdmissible_iff (X : State) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    ResidualAdmissibleState σ κ next ((unitEquiv i) (π,X)).val↔ResidualAdmissibleState σ κ next X := by
  have hs:=unitEquiv_structurallyAdmissibleAt_iff σ κ next X i π
  constructor
  · rintro ⟨hu,hn⟩
    have hx:=hs.mp hu
    exact ⟨hx,(unitEquiv_allNoLeading_iff σ κ next X i π hx).mp hn⟩
  · rintro ⟨hx,hn⟩
    exact ⟨hs.mpr hx,(unitEquiv_allNoLeading_iff σ κ next X i π hx).mpr hn⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
