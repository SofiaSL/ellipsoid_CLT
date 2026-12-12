import graph.offdiag.schur.source.clean_selected_raw_chart
import graph.offdiag.schur.open.clean_reduced_signed_weight
import graph.offdiag.schur.two.walk_clean_slot_rows
import graph.offdiag.schur.open.clean_rows_filter
import graph.multi.walk.clean.full_signed_family
import graph.offdiag.gram.two.trace_flat_clean_numeric

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open Stationary (setLength)
open TwoWalk (setLengths)
variable {I : Type} [Fintype I] {N d m : ℕ}

abbrev State (τ : I  →  FramedShape) (s : I  →  Fin 2) (N : ℕ) :=
  RawCleanUnitState (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) N
noncomputable def actualRaw (τ : I  →  FramedShape) (s : I  →  Fin 2) (X : State τ s N) :=
  MultiWalkChart.rawPairingEquiv τ s X.length X.raw
abbrev Numeric (τ : I  →  FramedShape) (s : I  →  Fin 2) (X : State τ s N) (d m : ℕ) :=
  GeneratedLabels τ X.length s (actualRaw τ s X) d m
abbrev RetainedValue (τ : I  →  FramedShape) (d m : ℕ) :=
  (VerticalRootPairGramWick.SourceRows τ  →  Fin m) × ((SourceCircles τ  →  Fin d) × (I  →  Fin d))
noncomputable def valueRaw (τ : I  →  FramedShape) (l : I  →  ℕ) (s : I  →  Fin 2)
    {P : RawPairing τ l s} (Y : GeneratedLabels τ l s P d m) : RetainedValue τ d m :=
  (fun v => Y.row (Quotient.mk _ (.inl v)),
    (fun v => Y.circle (Quotient.mk _ (.inl v)),
      fun b => Y.circle (Quotient.mk _ (.inr (.inr b)))))
noncomputable def value (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (X : State τ s N) (Y : Numeric τ s X d m) := valueRaw τ X.length s Y
noncomputable def ReducedRaw (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (l : I  →  ℕ) (P : RawPairing τ l s) : Prop :=
  Stationary.ActualNoLeadingOn τ l s Finset.univ P ∧
    Stationary.ActualNoLaterSingletonOn τ l s Finset.univ P
noncomputable def Reduced (τ : I  →  FramedShape) (s : I  →  Fin 2) (X : State τ s N) :=
  ReducedRaw τ s X.length (actualRaw τ s X)

private noncomputable def numericRawEqEquiv {τ : I  →  FramedShape} {l : I  →  ℕ}
    {s : I  →  Fin 2} {P Q : RawPairing τ l s} (h : P=Q) :
    GeneratedLabels τ l s P d m ≃ GeneratedLabels τ l s Q d m := by
  cases h
  exact Equiv.refl _
omit [Fintype I] in
private theorem numericRawEq_value {τ : I  →  FramedShape} {l : I  →  ℕ}
    {s : I  →  Fin 2} {P Q : RawPairing τ l s} (h : P=Q)
    (Y : GeneratedLabels τ l s P d m) :
    valueRaw τ l s (numericRawEqEquiv h Y)=valueRaw τ l s Y := by cases h;rfl
private noncomputable def numericLengthCastEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    {l k : I  →  ℕ} (h : l=k) (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) :
    GeneratedLabels τ k s (MultiWalkChart.rawPairingEquiv τ s k
      (rawLengthCast (MultiWalkChart.sourceDegree τ s) h P)) d m ≃
    GeneratedLabels τ l s (MultiWalkChart.rawPairingEquiv τ s l P) d m := by
  cases h
  exact Equiv.refl _
omit [Fintype I] in
private theorem numericLengthCast_value (τ : I  →  FramedShape) (s : I  →  Fin 2)
    {l k : I  →  ℕ} (h : l=k) (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l)
    (Y : GeneratedLabels τ k s (MultiWalkChart.rawPairingEquiv τ s k
      (rawLengthCast (MultiWalkChart.sourceDegree τ s) h P)) d m) :
    valueRaw τ l s (numericLengthCastEquiv τ s h P Y)=valueRaw τ k s Y := by cases h;rfl
private theorem reduced_lengthCast (τ : I  →  FramedShape) (s : I  →  Fin 2)
    {l k : I  →  ℕ} (h : l=k) (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) :
    ReducedRaw τ s k (MultiWalkChart.rawPairingEquiv τ s k
      (rawLengthCast (MultiWalkChart.sourceDegree τ s) h P))  ↔ 
    ReducedRaw τ s l (MultiWalkChart.rawPairingEquiv τ s l P) := by cases h;rfl
private noncomputable def numericStateEqEquiv {τ : I  →  FramedShape} {s : I  →  Fin 2}
    {X Y : State τ s N} (h : X=Y) : Numeric τ s X d m ≃ Numeric τ s Y d m := by
  cases h
  exact Equiv.refl _

/-- The data and its evaluation theorem are chosen together later. -/
structure PalettePackage (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (X Y : State τ s N) (d m : ℕ) where
  equiv : Numeric τ s Y d m ≃ Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m
  retained : ∀Z,value τ s X (equiv Z).1=value τ s Y Z
  reduced : ∀_Z : Numeric τ s Y d m,Reduced τ s Y  ↔  Reduced τ s X

section Open
variable (τ : I  →  FramedShape) (s : I  →  Fin 2) (X : State τ s N) (i : Fin N)
    (hs : X.source i=X.target i)
local notation "r" => MultiWalkChart.sourceDegree τ s
local notation "a" => MultiWalkChart.sourceAttachment τ
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary r a X.length X.raw X.labels i
  (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw r a X.length X.raw X.labels i
local notation "hP" => cleanActiveOpenWriter_crossing r a X.length X.raw X.labels i
  (openWriterCopyEq X i hs)
local notation "Q" => Chart.openRawRename τ s X.length b n P
local notation "hQ" => Chart.open_crossMates τ s X.length b n B P hP

include hs in
private theorem open_base_actual :
    Stationary.rawPairingEquiv τ X.length s b n Q=
      MultiWalkChart.rawPairingEquiv τ s (setLength X.length b n)
        (rawLengthCast r (setLength_current X.length b) X.raw) :=
  (Chart.open_raw_square τ s X.length b n P).symm.trans
    (congrArg (MultiWalkChart.rawPairingEquiv τ s (setLength X.length b n))
      (cleanActiveOpenWriterRaw_eq r a X.length X.raw X.labels i).symm)

private theorem open_written_actual (π : Equiv.Perm (Fin 2)) :
    actualRaw τ s (writeOpen X i hs π)=
      Stationary.openCleanRaw τ X.length s b (B).layout (B).side π Q := by
  let E0 := MultiWalkSource.OpenClean.rawPairingEquiv r X.length b n
  let E1 := MultiWalkSource.OpenClean.rawPairingEquiv r X.length b (n+2)
  have hw : (writeOpen X i hs π).raw = E1
      (StationaryGramSource.OpenClean.cleanRawInsert
        (MultiWalkSource.OpenClean.retainedDegree r X.length b) (B).layout (B).side π P) := by
    change E1 (StationaryGramSource.OpenClean.cleanRawInsert
      (MultiWalkSource.OpenClean.retainedDegree r X.length b) (B).layout (B).side π
        (E0.symm (E0 P))) = E1 (StationaryGramSource.OpenClean.cleanRawInsert
      (MultiWalkSource.OpenClean.retainedDegree r X.length b) (B).layout (B).side π P)
    exact congrArg (fun Q0 => E1 (StationaryGramSource.OpenClean.cleanRawInsert
      (MultiWalkSource.OpenClean.retainedDegree r X.length b) (B).layout (B).side π Q0))
      (E0.symm_apply_apply P)
  exact (congrArg (MultiWalkChart.rawPairingEquiv τ s (setLength X.length b (n+2))) hw).trans
    ((Chart.open_raw_square τ s X.length b (n+2) _).trans
      (congrArg (Stationary.rawPairingEquiv τ X.length s b (n+2))
        (Chart.openRawRename_insert τ s X.length b B π P)))

private noncomputable def open_base_numericEquiv :
    GeneratedLabels τ (setLength X.length b n) s
      (Stationary.rawPairingEquiv τ X.length s b n Q) d m ≃ Numeric τ s X d m :=
  (numericRawEqEquiv (open_base_actual τ s X i hs)).trans
    (numericLengthCastEquiv τ s (setLength_current X.length b) X.raw)

noncomputable def writeOpen_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric τ s (writeOpen X i hs π) d m ≃ Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m :=
  (numericRawEqEquiv (open_written_actual τ s X i hs π)).trans
    ((Stationary.openCleanGeneratedLabelProductEquiv τ X.length s b B π Q hQ).trans
      (Equiv.prodCongr (open_base_numericEquiv τ s X i hs) (Equiv.refl _)))

private theorem open_local_source_row (π : Equiv.Perm (Fin 2))
    (Y : GeneratedLabels τ (setLength X.length b (n+2)) s
      (Stationary.openCleanRaw τ X.length s b (B).layout (B).side π Q) d m) (v : VerticalRootPairGramWick.SourceRows τ) :
    (Stationary.openCleanGeneratedLabelProductEquiv τ X.length s b B π Q hQ Y).1.row
      (Quotient.mk _ (.inl v))=Y.row (Quotient.mk _ (.inl v)) := by
  exact StationaryGramSource.OpenClean.cleanLabels_old_row
    (Stationary.retainedDegree τ X.length s b) (Stationary.retainedAttachment τ X.length b)
    (Stationary.retainedFactorCircle τ X.length b) ⊥ B π Q hQ
    (Stationary.numericalLabelsEquiv τ X.length s b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (Stationary.retainedDegree τ X.length s b) (B).layout (B).side π Q) (Y.row,Y.circle))
      (.inl (.inl v))
private theorem open_local_source_circle (π : Equiv.Perm (Fin 2))
    (Y : GeneratedLabels τ (setLength X.length b (n+2)) s
      (Stationary.openCleanRaw τ X.length s b (B).layout (B).side π Q) d m) (v : SourceCircles τ) :
    (Stationary.openCleanGeneratedLabelProductEquiv τ X.length s b B π Q hQ Y).1.circle
      (Quotient.mk _ (.inl v))=Y.circle (Quotient.mk _ (.inl v)) := by
  exact StationaryGramSource.OpenClean.cleanLabels_old_circle
    (Stationary.retainedDegree τ X.length s b) (Stationary.retainedAttachment τ X.length b)
    (Stationary.retainedFactorCircle τ X.length b) ⊥ B π Q hQ
    (Stationary.numericalLabelsEquiv τ X.length s b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (Stationary.retainedDegree τ X.length s b) (B).layout (B).side π Q) (Y.row,Y.circle))
      (.inl (.inl v))
private theorem open_local_value (π : Equiv.Perm (Fin 2))
    (Y : GeneratedLabels τ (setLength X.length b (n+2)) s
      (Stationary.openCleanRaw τ X.length s b (B).layout (B).side π Q) d m) :
    valueRaw τ _ s (Stationary.openCleanGeneratedLabelProductEquiv
      τ X.length s b B π Q hQ Y).1=valueRaw τ _ s Y := by
  apply Prod.ext
  · funext v;exact open_local_source_row τ s X i hs π Y v
  · apply Prod.ext
    · funext v;exact open_local_source_circle τ s X i hs π Y v
    · funext c;exact Stationary.openCleanGeneratedLabels_output_circle τ X.length s b B π Q hQ Y c

private theorem open_base_value
    (Y : GeneratedLabels τ (setLength X.length b n) s
      (Stationary.rawPairingEquiv τ X.length s b n Q) d m) :
    value τ s X (open_base_numericEquiv τ s X i hs Y)=valueRaw τ _ s Y :=
  (numericLengthCast_value τ s (setLength_current X.length b) X.raw _).trans
    (numericRawEq_value (open_base_actual τ s X i hs) Y)

theorem writeOpen_retained_values (π : Equiv.Perm (Fin 2))
    (Y : Numeric τ s (writeOpen X i hs π) d m) :
    value τ s X (writeOpen_numericProductEquiv τ s X i hs π Y).1=
      value τ s (writeOpen X i hs π) Y := by
  let Y0 := numericRawEqEquiv (open_written_actual τ s X i hs π) Y
  exact (open_base_value τ s X i hs _).trans
    ((open_local_value τ s X i hs π Y0).trans
      (numericRawEq_value (open_written_actual τ s X i hs π) Y))

private theorem open_distinct_gaps : (B).layout.leftGap ≠ (B).layout.rightGap :=
  MultiWalkSource.OpenClean.clean_distinct_gaps_of_noSingleton r a X.length b B P hP
    (cleanActiveOpenWriter_rows r a X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows)
    (cleanActiveOpenWriterNormalizedAnchor r a X.length X.raw X.labels i (openWriterCopyEq X i hs) 0)
    (cleanActiveOpenWriterNormalizedAnchor_selected r a X.length X.raw X.labels i
      (openWriterCopyEq X i hs) 0)

theorem writeOpen_reduced_iff (hshape : ∀j,ProperHorizontalShape (τ j))
    (π : Equiv.Perm (Fin 2)) (Y : Numeric τ s (writeOpen X i hs π) d m) :
    Reduced τ s (writeOpen X i hs π)  ↔  Reduced τ s X := by
  let Y0 := numericRawEqEquiv (open_written_actual τ s X i hs π) Y
  have hg := Stationary.openClean_reduced_filter_iff τ X.length s b B π Q hQ
    (open_distinct_gaps τ s X i hs) Y0 hshape
  have hu := (congrArg (ReducedRaw τ s (setLength X.length b (n+2)))
    (open_written_actual τ s X i hs π)).to_iff
  have hl := (congrArg (ReducedRaw τ s (setLength X.length b n))
    (open_base_actual τ s X i hs)).to_iff
  exact hu.trans (hg.trans (hl.trans
    (reduced_lengthCast τ s (setLength_current X.length b) X.raw)))

noncomputable def writeOpen_palettePackage (hshape : ∀j,ProperHorizontalShape (τ j))
    (π : Equiv.Perm (Fin 2)) : PalettePackage τ s X (writeOpen X i hs π) d m where
  equiv := writeOpen_numericProductEquiv τ s X i hs π
  retained := writeOpen_retained_values τ s X i hs π
  reduced := writeOpen_reduced_iff τ s X i hs hshape π
end Open

section Distinct
variable (τ : I  →  FramedShape) (s : I  →  Fin 2) (X : State τ s N) (i : Fin N)
    (hne : X.DistinctAt i)
local notation "r" => MultiWalkChart.sourceDegree τ s
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "n" => X.length b
local notation "k" => X.length c
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "hP" => distinctBase_crossMates X i hne
local notation "Q" => Chart.distinctRawRename τ s X.length b c n k P
local notation "hQ" => Chart.distinct_crossMates τ s X.length b c n k e f side P hP

private theorem distinct_base_actual :
    TwoWalk.rawPairingEquiv τ X.length s b c hbc n k Q=
      MultiWalkChart.rawPairingEquiv τ s (setLengths X.length b c n k)
        (rawLengthCast r (distinctBaseLength_eq X i).symm X.raw) :=
  (Chart.distinct_raw_square τ s X.length b c hbc n k P).symm.trans
    (congrArg (MultiWalkChart.rawPairingEquiv τ s (setLengths X.length b c n k))
      (distinctBaseRaw_eq X i hne))

private theorem distinct_written_actual (π : Equiv.Perm (Fin 2)) :
    actualRaw τ s (distinctWrite X i hne π)=
      TwoWalk.rawPairingEquiv τ X.length s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (TwoWalk.retainedDegree τ X.length s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q) := by
  let E0 := MultiWalkSource.TwoWalk.rawPairingEquiv r X.length b c hbc n k
  let E1 := MultiWalkSource.TwoWalk.rawPairingEquiv r X.length b c hbc (n+1) (k+1)
  change MultiWalkChart.rawPairingEquiv τ s _
    (E1 (StationaryTwoWalkSource.rawInsert
      (MultiWalkSource.TwoWalk.retainedDegree r X.length b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (E0.symm (E0 P))))=_
  rw [Equiv.symm_apply_apply]
  exact (Chart.distinct_raw_square τ s X.length b c hbc (n+1) (k+1) _).trans
    (congrArg (TwoWalk.rawPairingEquiv τ X.length s b c hbc (n+1) (k+1))
      (Chart.distinctRawRename_insert τ s X.length b c _ _ side π P))

private noncomputable def distinct_base_numericEquiv :
    GeneratedLabels τ (setLengths X.length b c n k) s
      (TwoWalk.rawPairingEquiv τ X.length s b c hbc n k Q) d m ≃ Numeric τ s X d m :=
  (numericRawEqEquiv (distinct_base_actual τ s X i hne)).trans
    (numericLengthCastEquiv τ s (distinctBaseLength_eq X i).symm X.raw)

noncomputable def distinctWrite_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric τ s (distinctWrite X i hne π) d m ≃ Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m :=
  (numericRawEqEquiv (distinct_written_actual τ s X i hne π)).trans
    ((TwoWalk.cleanGeneratedLabelProductEquiv τ X.length s b c hbc e f side π Q hQ).trans
      (Equiv.prodCongr (distinct_base_numericEquiv τ s X i hne) (Equiv.refl _)))

private theorem distinct_base_value
    (Y : GeneratedLabels τ (setLengths X.length b c n k) s
      (TwoWalk.rawPairingEquiv τ X.length s b c hbc n k Q) d m) :
    value τ s X (distinct_base_numericEquiv τ s X i hne Y)=valueRaw τ _ s Y :=
  (numericLengthCast_value τ s (distinctBaseLength_eq X i).symm X.raw _).trans
    (numericRawEq_value (distinct_base_actual τ s X i hne) Y)

theorem distinctWrite_retained_values (π : Equiv.Perm (Fin 2))
    (Y : Numeric τ s (distinctWrite X i hne π) d m) :
    value τ s X (distinctWrite_numericProductEquiv τ s X i hne π Y).1=
      value τ s (distinctWrite X i hne π) Y := by
  let Y0 := numericRawEqEquiv (distinct_written_actual τ s X i hne π) Y
  apply (distinct_base_value τ s X i hne _).trans
  apply Eq.trans _ (numericRawEq_value (distinct_written_actual τ s X i hne π) Y)
  apply Prod.ext
  · funext v
    exact TwoWalk.cleanGeneratedLabels_source_row τ X.length s b c hbc e f side π Q hQ Y0 v
  · apply Prod.ext
    · funext v
      exact TwoWalk.cleanGeneratedLabels_source_circle τ X.length s b c hbc e f side π Q hQ Y0 v
    · funext outCopy
      exact TwoWalk.cleanGeneratedLabels_output_circle τ X.length s b c hbc e f side π Q hQ Y0 outCopy

theorem distinctWrite_reduced_iff (hshape : ∀j,ProperHorizontalShape (τ j))
    (π : Equiv.Perm (Fin 2)) (Y : Numeric τ s (distinctWrite X i hne π) d m) :
    Reduced τ s (distinctWrite X i hne π)  ↔  Reduced τ s X := by
  let Y0 := numericRawEqEquiv (distinct_written_actual τ s X i hne π) Y
  have hg := TwoWalk.clean_reduced_filter_iff τ X.length s b c hbc e f side π Q hQ Y0 hshape
  have hu := (congrArg (ReducedRaw τ s (setLengths X.length b c (n+1) (k+1)))
    (distinct_written_actual τ s X i hne π)).to_iff
  have hl := (congrArg (ReducedRaw τ s (setLengths X.length b c n k))
    (distinct_base_actual τ s X i hne)).to_iff
  exact hu.trans (hg.trans (hl.trans
    (reduced_lengthCast τ s (distinctBaseLength_eq X i).symm X.raw)))

noncomputable def distinctWrite_palettePackage (hshape : ∀j,ProperHorizontalShape (τ j))
    (π : Equiv.Perm (Fin 2)) : PalettePackage τ s X (distinctWrite X i hne π) d m where
  equiv := distinctWrite_numericProductEquiv τ s X i hne π
  retained := distinctWrite_retained_values τ s X i hne π
  reduced := distinctWrite_reduced_iff τ s X i hne hshape π
end Distinct

private noncomputable def paletteTargetCast (τ : I  →  FramedShape) (s : I  →  Fin 2)
    {X Y Z : State τ s N} (h : Y=Z) (E : PalettePackage τ s X Y d m) :
    PalettePackage τ s X Z d m := by
  cases h
  exact E

/-- The branch is the actual writer's computed source/target test. -/
noncomputable def unit_palettePackage (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    PalettePackage τ s X (unitWritten X i π) d m := by
  by_cases h : X.DistinctAt i
  · let E := distinctWrite_palettePackage τ s X i h hshape π (d:=d) (m:=m)
    exact paletteTargetCast τ s (unitEquiv_apply_distinct i π X h).symm E
  · have hs : X.source i=X.target i := not_not.mp h
    let E := writeOpen_palettePackage τ s X i hs hshape π (d:=d) (m:=m)
    exact paletteTargetCast τ s (unitEquiv_apply_same i π X hs).symm E

noncomputable def unit_numericProductEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Numeric τ s (unitWritten X i π) d m ≃ Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m :=
  (unit_palettePackage τ s hshape X i π).equiv

theorem unit_retained_values (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (Y : Numeric τ s (unitWritten X i π) d m) :
    value τ s X (unit_numericProductEquiv τ s hshape X i π Y).1=
      value τ s (unitWritten X i π) Y :=
  (unit_palettePackage τ s hshape X i π).retained Y

theorem unit_reduced_iff (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N)
    (i : Fin N) (π : Equiv.Perm (Fin 2)) (Y : Numeric τ s (unitWritten X i π) d m) :
    Reduced τ s (unitWritten X i π)  ↔  Reduced τ s X :=
  (unit_palettePackage τ s hshape X i π).reduced Y

section SignedMass
variable (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀j,ProperHorizontalShape (τ j))

noncomputable def rootWeight (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) (Y : Numeric τ s X d m) : ℝ :=
  ∏b : I,schurSourceProjectedRootWeight (kind b) (s b)
    (Y.circle (Quotient.mk _ (.inr (.inr b))))
noncomputable def reducedLabelSum (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  ∑Y : Numeric τ s X d m,if Reduced τ s X then rootWeight τ s X kind Y else 0
noncomputable def orientedUnitMass (d m : ℕ) : ℝ :=
  (m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4
noncomputable def signedMass (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  reducedLabelSum (m:=m) τ s X kind*(d : ℝ)⁻¹^(2*Nat.card (Row τ X.length))

private theorem fresh_card : Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m)=m*d.descFactorial 2 := by
  rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

theorem unit_reducedLabelSum (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    reducedLabelSum (m:=m) τ s (unitWritten X i π) kind=
      reducedLabelSum (m:=m) τ s X kind*((m : ℝ)*(d.descFactorial 2 : ℝ)) := by
  let E := unit_palettePackage τ s hshape X i π (d:=d) (m:=m)
  let g : Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m  →  ℝ := fun p =>
    if Reduced τ s X then rootWeight τ s X kind p.1 else 0
  have hpoint (Y : Numeric τ s (unitWritten X i π) d m) :
      g (E.equiv Y)=if Reduced τ s (unitWritten X i π) then
        rootWeight τ s (unitWritten X i π) kind Y else 0 := by
    have he : rootWeight τ s X kind (E.equiv Y).1=
        rootWeight τ s (unitWritten X i π) kind Y := by
      apply Finset.prod_congr rfl
      intro b _
      exact congrArg (schurSourceProjectedRootWeight (kind b) (s b))
        (congrFun (congrArg (fun v : RetainedValue τ d m => v.2.2) (E.retained Y)) b)
    by_cases hr : Reduced τ s X
    · simp only [g,ite_eq_left hr,ite_eq_left ((E.reduced Y).mpr hr),he]
    · simp only [g,ite_eq_right hr,ite_eq_right (fun hy => hr ((E.reduced Y).mp hy))]
  calc
    _=∑Y : Numeric τ s (unitWritten X i π) d m,g (E.equiv Y) := by
      apply Finset.sum_congr rfl
      intro Y _
      exact (hpoint Y).symm
    _=∑p : Numeric τ s X d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m,g p := E.equiv.sum_comp g
    _=_ := by
      rw [Fintype.sum_prod_type]
      simp only [g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hc : (Fintype.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) : ℝ)=(m : ℝ)*(d.descFactorial 2 : ℝ) := by
        rw [←Nat.card_eq_fintype_card,fresh_card,Nat.cast_mul]
      rw [hc,←Finset.mul_sum]
      unfold reducedLabelSum
      ring

private theorem physical_rows_card (l : I  →  ℕ) :
    Nat.card (Row τ l)=Nat.card (VerticalRootPairGramWick.SourceRows τ)+∑b : I,(l b+1) := by
  simp only [Row,VerticalRootPairGramWick.WalkRows,Nat.card_sum,Nat.card_sigma,Nat.card_fin]

theorem unit_physical_rows_card (X : State τ s N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Nat.card (Row τ (unitWritten X i π).length)=Nat.card (Row τ X.length)+2 := by
  have hs : (∑b : I,((unitWritten X i π).length b+1))=(∑b : I,(X.length b+1))+2 := by
    calc
      _=∑b : I,((X.length b+1)+(if X.source i=b then 1 else 0)+
          (if X.target i=b then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro b _
        change ((unitEquiv i) (π,X)).val.length b+1=_
        rw [unitEquiv_length]
        omega
      _=_ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [physical_rows_card,physical_rows_card,hs]
  omega

/-- The exact signed old palette and ALL reduced selectors are retained.
This equality includes empty palettes and d=0; no absolute value is used. -/
theorem unit_signedMass (hshape : ∀j,ProperHorizontalShape (τ j)) (X : State τ s N) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    signedMass (m:=m) τ s (unitWritten X i π) kind=
      signedMass (m:=m) τ s X kind*orientedUnitMass d m := by
  unfold signedMass orientedUnitMass
  rw [unit_reducedLabelSum (m:=m) τ s hshape,unit_physical_rows_card τ s,
    Nat.mul_add,pow_add]
  ring

noncomputable def rawReducedMass (l : I  →  ℕ)
    (P : RawPairing τ l s) (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) : ℝ :=
  (Stationary.actualNoLeadingIndicator τ l s Finset.univ P*
    Stationary.actualNoLaterSingletonIndicator τ l s Finset.univ P)*
      Stationary.actualSignedRootMass (m:=m) τ l s P kind

theorem signedMass_eq_original (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    signedMass (m:=m) τ s X kind=rawReducedMass (m:=m) τ s X.length (actualRaw τ s X) kind := by
  by_cases hn : Stationary.ActualNoLeadingOn τ X.length s Finset.univ (actualRaw τ s X)
  <;> by_cases hr : Stationary.ActualNoLaterSingletonOn τ X.length s Finset.univ (actualRaw τ s X)
  <;> simp only [signedMass,reducedLabelSum,Reduced,ReducedRaw,rootWeight,rawReducedMass,
    Stationary.actualNoLeadingIndicator,Stationary.actualNoLaterSingletonIndicator,
    Stationary.actualSignedRootMass,hn,hr,and_true,and_false,
    ite_eq_left,ite_false,Finset.sum_const_zero,zero_mul,one_mul]

end SignedMass

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
