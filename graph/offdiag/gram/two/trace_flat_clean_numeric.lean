import graph.offdiag.gram.two.trace_flat_open_clean_labels
import graph.offdiag.gram.two.trace_flat_physical_matchings
import graph.multi.walk.clean.full_signed_family
import graph.finite.strip

/-!
# Trace flat clean numeric

This module collects the following parts, each in its own section:

- `trace_flat_clean_numeric_state`
- `trace_flat_clean_numeric_stream`
-/

/-! ## `trace_flat_clean_numeric_state` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open SchurSourcePhysical.Stationary (setLength)
open SchurSourcePhysical.TwoWalk (setLengths)
variable {N d m : ℕ}
abbrev State (N : ℕ) := RawCleanUnitState sourceDegree sourceAttachment N
abbrev Numeric (X : State N) (d m : ℕ) := ProperNumericLabels X.length X.raw d m
abbrev Fresh (d m : ℕ) := Fin m × (Fin 2 ↪ Fin d)
noncomputable def Held (X : State N) (a a' : SourceFactor) : Prop :=
  X.raw.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots X.length) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩
noncomputable def A (X : State N) : ℕ :=
  MultiWalkSource.twoTraceCrossingCount Prod.fst X.length X.raw

private noncomputable def numericRawEqEquiv {l : Fin 2  →  ℕ}
    {P Q : NativeRaw l} (h : P = Q) :
    ProperNumericLabels l P d m ≃ ProperNumericLabels l Q d m := by
  cases h
  exact Equiv.refl _
private noncomputable def numericLengthCastEquiv {l k : Fin 2  →  ℕ}
    (h : l = k) (P : NativeRaw l) :
    ProperNumericLabels k (rawLengthCast sourceDegree h P) d m ≃
      ProperNumericLabels l P d m := by
  cases h
  exact Equiv.refl _
private theorem held_lengthCast {l k : Fin 2  →  ℕ} (h : l = k)
    (P : NativeRaw l) (a a' : SourceFactor) :
    (rawLengthCast sourceDegree h P).val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots k) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩  ↔ 
      P.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots l) = ⟨.inl a',⟨0,by change 0<1;omega⟩⟩ := by
  cases h
  rfl
private theorem noLeading_lengthCast {l k : Fin 2  →  ℕ} (h : l = k)
    (P : NativeRaw l) :
    AllNoLeading sourceDegree k (rawLengthCast sourceDegree h P)  ↔ 
      AllNoLeading sourceDegree l P := by
  cases h
  rfl
private theorem count_lengthCast {l k : Fin 2  →  ℕ} (h : l = k) (P : NativeRaw l) :
    MultiWalkSource.twoTraceCrossingCount Prod.fst k (rawLengthCast sourceDegree h P) =
      MultiWalkSource.twoTraceCrossingCount Prod.fst l P := by
  cases h
  rfl
private noncomputable def numericStateEqEquiv {X Y : State N} (h : X = Y) :
    Numeric X d m ≃ Numeric Y d m := by
  cases h
  exact Equiv.refl _

section ActualOpen
variable (X : State N) (i : Fin N) (hs : X.source i = X.target i)
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "B" => cleanActiveOpenWriterBoundary sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw sourceDegree sourceAttachment X.length X.raw X.labels i
local notation "hp" => cleanActiveOpenWriter_crossing sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "ha" => cleanActiveOpenWriterNormalizedAnchor_selected sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hr" => cleanActiveOpenWriter_rows sourceDegree sourceAttachment
  X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows

private theorem open_base_raw :
    FlatTwoPath.OpenClean.rawChart X.length b n P =
      rawLengthCast sourceDegree (setLength_current X.length b) X.raw :=
  (cleanActiveOpenWriterRaw_eq sourceDegree sourceAttachment X.length X.raw X.labels i).symm

private theorem open_written_raw (π : Equiv.Perm (Fin 2)) :
    (writeOpen X i hs π).raw = FlatTwoPath.OpenClean.insertedRaw X.length b B π P := by
  let E0 := MultiWalkSource.OpenClean.rawPairingEquiv sourceDegree X.length b n
  let E1 := MultiWalkSource.OpenClean.rawPairingEquiv sourceDegree X.length b (n+2)
  change E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π
    (E0.symm (E0 P))) = E1 (StationaryGramSource.OpenClean.cleanRawInsert
      (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π P)
  exact congrArg (fun Q => E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π Q))
    (E0.symm_apply_apply P)

private noncomputable def open_base_numericEquiv :
    ProperNumericLabels (setLength X.length b n)
      (FlatTwoPath.OpenClean.rawChart X.length b n P) d m ≃ Numeric X d m :=
  (numericRawEqEquiv (open_base_raw X i)).trans
    (numericLengthCastEquiv (setLength_current X.length b) X.raw)

noncomputable def writeOpen_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric (writeOpen X i hs π) d m ≃ Numeric X d m × Fresh d m :=
  (numericRawEqEquiv (open_written_raw X i hs π)).trans
    ((FlatTwoPath.OpenClean.cleanNumericLabelProductEquiv X.length b B π P hp).trans
      (Equiv.prodCongr (open_base_numericEquiv X i) (Equiv.refl _)))

theorem writeOpen_held_iff (π : Equiv.Perm (Fin 2)) (a a' : SourceFactor) :
    Held (writeOpen X i hs π) a a'  ↔  Held X a a' := by
  change (writeOpen X i hs π).raw.val _ = _  ↔  _
  rw [open_written_raw]
  apply (FlatTwoPath.OpenClean.insertedRaw_source_mate_iff X.length b B π P a a').trans
  have heq := congrArg (fun Q : NativeRaw (setLength X.length b n) =>
    Q.val (⟨.inl a,⟨0,by change 0<1;omega⟩⟩ : NativeSlots (setLength X.length b n)) =
      ⟨.inl a',⟨0,by change 0<1;omega⟩⟩) (open_base_raw X i)
  exact (Iff.of_eq heq).trans (held_lengthCast (setLength_current X.length b) X.raw a a')

theorem writeOpen_allNoLeading_iff_of_numeric (π : Equiv.Perm (Fin 2))
    (Y : Numeric (writeOpen X i hs π) d m) :
    AllNoLeading sourceDegree (writeOpen X i hs π).length (writeOpen X i hs π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  let Y0 := numericRawEqEquiv (open_written_raw X i hs π) Y
  let X0 := (FlatTwoPath.OpenClean.cleanNumericLabelProductEquiv X.length b B π P hp Y0).1
  have h := FlatTwoPath.OpenClean.clean_allNoLeading_iff X.length b B π P hp
    hr (anchor 0) (ha 0) X0 Y0
  have hu := (congrArg (AllNoLeading sourceDegree (setLength X.length b (n+2)))
    (open_written_raw X i hs π)).to_iff
  have hl := (congrArg (AllNoLeading sourceDegree (setLength X.length b n))
    (open_base_raw X i)).to_iff
  exact hu.trans (h.trans (hl.trans
    (noLeading_lengthCast (setLength_current X.length b) X.raw)))

theorem writeOpen_A (π : Equiv.Perm (Fin 2)) : A (writeOpen X i hs π) = A X := by
  change MultiWalkSource.twoTraceCrossingCount Prod.fst
      (setLength X.length b (n+2)) (writeOpen X i hs π).raw = A X
  have hu := congrArg (fun Q : NativeRaw (setLength X.length b (n+2)) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLength X.length b (n+2)) Q)
      (open_written_raw X i hs π)
  have hl := congrArg (fun Q : NativeRaw (setLength X.length b n) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLength X.length b n) Q)
      (open_base_raw X i)
  exact hu.trans ((FlatTwoPath.OpenClean.insertedRaw_originalCrossingCount
    X.length b B π P).trans
      (hl.trans (count_lengthCast (setLength_current X.length b) X.raw)))
end ActualOpen

section ActualDistinct
variable (X : State N) (i : Fin N) (hne : X.DistinctAt i)
local notation "b" => distinctSource X i
local notation "c" => distinctTarget X i
local notation "hbc" => distinctCopies_ne X i hne
local notation "n" => X.length b
local notation "k" => X.length c
local notation "e" => distinctSourceEdge X i
local notation "f" => distinctTargetEdge X i
local notation "side" => distinctBaseSide X i hne
local notation "P" => distinctStationaryRaw X i hne
local notation "hp" => distinctBase_crossMates X i hne

private theorem distinct_base_raw :
    DistinctSelected.rawChart X.length b c hbc n k P =
      rawLengthCast sourceDegree (distinctBaseLength_eq X i).symm X.raw :=
  distinctBaseRaw_eq X i hne

private theorem distinct_written_raw (π : Equiv.Perm (Fin 2)) :
    (distinctWrite X i hne π).raw =
      DistinctSelected.insertedRaw X.length b c hbc e f side π P := by
  let E0 := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree X.length b c hbc n k
  let E1 := MultiWalkSource.TwoWalk.rawPairingEquiv sourceDegree X.length b c hbc (n+1) (k+1)
  change E1 (StationaryTwoWalkSource.rawInsert (DistinctSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (E0.symm (E0 P))) =
      E1 (StationaryTwoWalkSource.rawInsert (DistinctSelected.retainedDegree X.length b c)
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)
  exact congrArg (fun Q => E1 (StationaryTwoWalkSource.rawInsert
    (DistinctSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q)) (E0.symm_apply_apply P)

private noncomputable def distinct_base_numericEquiv :
    ProperNumericLabels (setLengths X.length b c n k)
      (DistinctSelected.rawChart X.length b c hbc n k P) d m ≃ Numeric X d m :=
  (numericRawEqEquiv (distinct_base_raw X i hne)).trans
    (numericLengthCastEquiv (distinctBaseLength_eq X i).symm X.raw)

noncomputable def distinctWrite_numericProductEquiv (π : Equiv.Perm (Fin 2)) :
    Numeric (distinctWrite X i hne π) d m ≃ Numeric X d m × Fresh d m :=
  (numericRawEqEquiv (distinct_written_raw X i hne π)).trans
    ((DistinctSelected.cleanNumericLabelProductEquiv X.length b c hbc e f side π P hp).trans
      (Equiv.prodCongr (distinct_base_numericEquiv X i hne) (Equiv.refl _)))

theorem distinctWrite_held_iff (π : Equiv.Perm (Fin 2)) (a a' : SourceFactor) :
    Held (distinctWrite X i hne π) a a'  ↔  Held X a a' := by
  change (distinctWrite X i hne π).raw.val _ = _  ↔  _
  rw [distinct_written_raw]
  apply (DistinctSelected.insertedRaw_source_mate_iff X.length b c hbc e f side π P a a').trans
  rw [distinct_base_raw]
  exact held_lengthCast (distinctBaseLength_eq X i).symm X.raw a a'

theorem distinctWrite_allNoLeading_iff (π : Equiv.Perm (Fin 2)) :
    AllNoLeading sourceDegree (distinctWrite X i hne π).length (distinctWrite X i hne π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  have h := DistinctSelected.clean_allNoLeading_iff X.length b c hbc e f side π P hp
  have hu := (congrArg (AllNoLeading sourceDegree (setLengths X.length b c (n+1) (k+1)))
    (distinct_written_raw X i hne π)).to_iff
  have hl := (congrArg (AllNoLeading sourceDegree (setLengths X.length b c n k))
    (distinct_base_raw X i hne)).to_iff
  exact hu.trans (h.trans (hl.trans
    (noLeading_lengthCast (distinctBaseLength_eq X i).symm X.raw)))

theorem distinctWrite_A (π : Equiv.Perm (Fin 2)) :
    A (distinctWrite X i hne π) = A X + 4 := by
  change MultiWalkSource.twoTraceCrossingCount Prod.fst
      (setLengths X.length b c (n+1) (k+1)) (distinctWrite X i hne π).raw = A X + 4
  have hu := congrArg (fun Q : NativeRaw (setLengths X.length b c (n+1) (k+1)) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLengths X.length b c (n+1) (k+1)) Q)
      (distinct_written_raw X i hne π)
  have hl := congrArg (fun Q : NativeRaw (setLengths X.length b c n k) =>
    MultiWalkSource.twoTraceCrossingCount Prod.fst (setLengths X.length b c n k) Q)
      (distinct_base_raw X i hne)
  exact hu.trans ((DistinctSelected.insertedRaw_originalCrossingCount
    X.length b c hbc e f side π P).trans
      (congrArg (fun x => x+4)
        (hl.trans (count_lengthCast (distinctBaseLength_eq X i).symm X.raw))))
end ActualDistinct

section ActualUnit
variable (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2))
noncomputable def unitEquiv_numericProductEquiv :
    Numeric (unitWritten X i π) d m ≃ Numeric X d m × Fresh d m := by
  by_cases h : X.DistinctAt i
  · exact (numericStateEqEquiv (unitEquiv_apply_distinct i π X h)).trans
      (distinctWrite_numericProductEquiv X i h π)
  · have hs : X.source i = X.target i := not_not.mp h
    exact (numericStateEqEquiv (unitEquiv_apply_same i π X hs)).trans
      (writeOpen_numericProductEquiv X i hs π)

theorem unitEquiv_held_iff (a a' : SourceFactor) :
    Held (unitWritten X i π) a a'  ↔  Held X a a' := by
  by_cases h : X.DistinctAt i
  · change Held ((unitEquiv i) (π,X)).val a a'  ↔  _
    rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_held_iff X i h π a a'
  · have hs : X.source i = X.target i := not_not.mp h
    change Held ((unitEquiv i) (π,X)).val a a'  ↔  _
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_held_iff X i hs π a a'

theorem unitEquiv_allNoLeading_iff_of_numeric (Y : Numeric (unitWritten X i π) d m) :
    AllNoLeading sourceDegree (unitWritten X i π).length (unitWritten X i π).raw  ↔ 
      AllNoLeading sourceDegree X.length X.raw := by
  by_cases h : X.DistinctAt i
  · change AllNoLeading sourceDegree ((unitEquiv i) (π,X)).val.length
      ((unitEquiv i) (π,X)).val.raw  ↔  _
    rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_allNoLeading_iff X i h π
  · have hs : X.source i = X.target i := not_not.mp h
    have Y0 : Numeric (writeOpen X i hs π) d m :=
      numericStateEqEquiv (unitEquiv_apply_same i π X hs) Y
    change AllNoLeading sourceDegree ((unitEquiv i) (π,X)).val.length
      ((unitEquiv i) (π,X)).val.raw  ↔  _
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_allNoLeading_iff_of_numeric X i hs π Y0

theorem unitEquiv_A :
    A (unitWritten X i π) = A X + if X.source i  ≠  X.target i then 4 else 0 := by
  by_cases h : X.DistinctAt i
  · have hw : unitWritten X i π = distinctWrite X i h π :=
      unitEquiv_apply_distinct i π X h
    calc
      _ = A (distinctWrite X i h π) := congrArg A hw
      _ = A X + 4 := distinctWrite_A X i h π
      _ = _ := by
        have hn : X.source i ≠ X.target i := h
        rw [ite_eq_left hn]
  · have hs : X.source i = X.target i := not_not.mp h
    have hw : unitWritten X i π = writeOpen X i hs π :=
      unitEquiv_apply_same i π X hs
    calc
      _ = A (writeOpen X i hs π) := congrArg A hw
      _ = A X := writeOpen_A X i hs π
      _ = _ := by
        rw [ite_eq_right (show ¬ X.source i ≠ X.target i from fun hn => hn hs),Nat.add_zero]
end ActualUnit

section OwnGeneratedDeficit
noncomputable def Deficit (X : State N) : ℤ := nativeDimensionDeficit X.length X.raw
private noncomputable def rowCard (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℕ :=
  Nat.card (Quotient (MultiWalkSource.rowSetoid sourceDegree sourceAttachment l P))
private noncomputable def circleCard (l : Fin 2  →  ℕ) (P : NativeRaw l) : ℕ :=
  Nat.card (Quotient (fullCircleSetoid l P))
private theorem rowCard_lengthCast {l k : Fin 2  →  ℕ} (h : l = k) (P : NativeRaw l) :
    rowCard k (rawLengthCast sourceDegree h P) = rowCard l P := by cases h; rfl
private theorem circleCard_lengthCast {l k : Fin 2  →  ℕ} (h : l = k) (P : NativeRaw l) :
    circleCard k (rawLengthCast sourceDegree h P) = circleCard l P := by cases h; rfl

private theorem open_classCards (X : State N) (i : Fin N)
    (hs : X.source i = X.target i) (π : Equiv.Perm (Fin 2)) :
    rowCard (writeOpen X i hs π).length (writeOpen X i hs π).raw = rowCard X.length X.raw + 1 ∧
      circleCard (writeOpen X i hs π).length (writeOpen X i hs π).raw = circleCard X.length X.raw + 2 := by
  let b := openWriterCopy X i
  let n := X.length b
  let B := cleanActiveOpenWriterBoundary sourceDegree sourceAttachment X.length X.raw X.labels i
    (openWriterCopyEq X i hs)
  let P := cleanActiveOpenWriterRaw sourceDegree sourceAttachment X.length X.raw X.labels i
  let hp := cleanActiveOpenWriter_crossing sourceDegree sourceAttachment X.length X.raw X.labels i
    (openWriterCopyEq X i hs)
  let Q := StationaryGramSource.OpenClean.cleanRawInsert
    (FlatTwoPath.OpenClean.retainedDegree X.length b) (B).layout (B).side π P
  let ER := (FlatTwoPath.OpenClean.rowQuotientChart X.length b (n+2) Q).symm.trans
    ((StationaryGramSource.OpenClean.rowQuotientEquiv
      (FlatTwoPath.OpenClean.retainedDegree X.length b)
      (FlatTwoPath.OpenClean.retainedAttachment X.length b) B π P hp).trans
        (Equiv.sumCongr (FlatTwoPath.OpenClean.rowQuotientChart X.length b n P) (Equiv.refl _)))
  let EC := (FlatTwoPath.OpenClean.circleQuotientChart X.length b (n+2) Q).symm.trans
    ((StationaryGramSource.OpenClean.circleQuotientEquiv
      (FlatTwoPath.OpenClean.retainedDegree X.length b)
      (FlatTwoPath.OpenClean.retainedFactorCircle X.length b) ⊥ (B).layout (B).side π P).trans
        (Equiv.sumCongr (FlatTwoPath.OpenClean.circleQuotientChart X.length b n P) (Equiv.refl _)))
  have hr := (Nat.card_congr ER).trans Nat.card_sum
  have hc := (Nat.card_congr EC).trans Nat.card_sum
  simp only [Nat.card_fin] at hr hc
  change rowCard (setLength X.length b (n+2)) (FlatTwoPath.OpenClean.insertedRaw X.length b B π P) =
    rowCard (setLength X.length b n) (FlatTwoPath.OpenClean.rawChart X.length b n P) + 1 at hr
  change circleCard (setLength X.length b (n+2)) (FlatTwoPath.OpenClean.insertedRaw X.length b B π P) =
    circleCard (setLength X.length b n) (FlatTwoPath.OpenClean.rawChart X.length b n P) + 2 at hc
  constructor
  · change rowCard (setLength X.length b (n+2)) _ = _
    rw [open_written_raw]
    exact hr.trans (congrArg (fun z => z+1)
      ((congrArg (rowCard (setLength X.length b n)) (open_base_raw X i)).trans
        (rowCard_lengthCast (setLength_current X.length b) X.raw)))
  · change circleCard (setLength X.length b (n+2)) _ = _
    rw [open_written_raw]
    exact hc.trans (congrArg (fun z => z+2)
      ((congrArg (circleCard (setLength X.length b n)) (open_base_raw X i)).trans
        (circleCard_lengthCast (setLength_current X.length b) X.raw)))

private theorem distinct_classCards (X : State N) (i : Fin N)
    (hne : X.DistinctAt i) (π : Equiv.Perm (Fin 2)) :
    rowCard (distinctWrite X i hne π).length (distinctWrite X i hne π).raw = rowCard X.length X.raw + 1 ∧
      circleCard (distinctWrite X i hne π).length (distinctWrite X i hne π).raw = circleCard X.length X.raw + 2 := by
  let b := distinctSource X i
  let c := distinctTarget X i
  let hbc := distinctCopies_ne X i hne
  let n := X.length b
  let k := X.length c
  let e := distinctSourceEdge X i
  let f := distinctTargetEdge X i
  let side := distinctBaseSide X i hne
  let P := distinctStationaryRaw X i hne
  let hp := distinctBase_crossMates X i hne
  let Q := StationaryTwoWalkSource.rawInsert (DistinctSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P
  let ER := (DistinctSelected.rowQuotientChart X.length b c hbc (n+1) (k+1) Q).symm.trans
    ((StationaryTwoWalkSource.rowQuotientEquiv (DistinctSelected.retainedDegree X.length b c)
      (DistinctSelected.retainedAttachment X.length b c) e f side π P hp).trans
        (Equiv.sumCongr (DistinctSelected.rowQuotientChart X.length b c hbc n k P) (Equiv.refl _)))
  let EC := (DistinctSelected.circleQuotientChart X.length b c hbc (n+1) (k+1) Q).symm.trans
    ((StationaryTwoWalkSource.circleQuotientEquiv (DistinctSelected.retainedDegree X.length b c)
      (DistinctSelected.retainedFactorCircle X.length b c) ⊥
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P).trans
        (Equiv.sumCongr (DistinctSelected.circleQuotientChart X.length b c hbc n k P) (Equiv.refl _)))
  have hr := (Nat.card_congr ER).trans Nat.card_sum
  have hc := (Nat.card_congr EC).trans Nat.card_sum
  simp only [Nat.card_fin] at hr hc
  change rowCard (setLengths X.length b c (n+1) (k+1))
    (DistinctSelected.insertedRaw X.length b c hbc e f side π P) =
      rowCard (setLengths X.length b c n k) (DistinctSelected.rawChart X.length b c hbc n k P)+1 at hr
  change circleCard (setLengths X.length b c (n+1) (k+1))
    (DistinctSelected.insertedRaw X.length b c hbc e f side π P) =
      circleCard (setLengths X.length b c n k) (DistinctSelected.rawChart X.length b c hbc n k P)+2 at hc
  constructor
  · change rowCard (setLengths X.length b c (n+1) (k+1)) _ = _
    rw [distinct_written_raw]
    exact hr.trans (congrArg (fun z => z+1)
      ((congrArg (rowCard (setLengths X.length b c n k)) (distinct_base_raw X i hne)).trans
        (rowCard_lengthCast (distinctBaseLength_eq X i).symm X.raw)))
  · change circleCard (setLengths X.length b c (n+1) (k+1)) _ = _
    rw [distinct_written_raw]
    exact hc.trans (congrArg (fun z => z+2)
      ((congrArg (circleCard (setLengths X.length b c n k)) (distinct_base_raw X i hne)).trans
        (circleCard_lengthCast (distinctBaseLength_eq X i).symm X.raw)))

/-- Exact OWN generated deficit, using genuine quotient equivalences.
It is not inferred from palette cardinality or inherited PT slack. -/
theorem unitEquiv_deficit (X : State N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Deficit (unitWritten X i π) = Deficit X := by
  have hr : rowCard (unitWritten X i π).length (unitWritten X i π).raw = rowCard X.length X.raw+1 := by
    by_cases h : X.DistinctAt i
    · change rowCard ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw = _
      rw [unitEquiv_apply_distinct i π X h]
      exact (distinct_classCards X i h π).1
    · have hs : X.source i = X.target i := not_not.mp h
      change rowCard ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw = _
      rw [unitEquiv_apply_same i π X hs]
      exact (open_classCards X i hs π).1
  have hc : circleCard (unitWritten X i π).length (unitWritten X i π).raw = circleCard X.length X.raw+2 := by
    by_cases h : X.DistinctAt i
    · change circleCard ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw = _
      rw [unitEquiv_apply_distinct i π X h]
      exact (distinct_classCards X i h π).2
    · have hs : X.source i = X.target i := not_not.mp h
      change circleCard ((unitEquiv i) (π,X)).val.length ((unitEquiv i) (π,X)).val.raw = _
      rw [unitEquiv_apply_same i π X hs]
      exact (open_classCards X i hs π).2
  have h0 := unitEquiv_length i π X 0
  have h1 := unitEquiv_length i π X 1
  have hl : ((unitWritten X i π).length 0+1)+((unitWritten X i π).length 1+1) =
      (X.length 0+1)+(X.length 1+1)+2 := by
    change (((unitEquiv i) (π,X)).val.length 0+1)+(((unitEquiv i) (π,X)).val.length 1+1) = _
    rw [h0,h1]
    generalize hs : X.source i = a
    generalize ht : X.target i = b
    fin_cases a <;> fin_cases b <;> simp <;> omega
  unfold Deficit nativeDimensionDeficit
  change 2*((((unitWritten X i π).length 0+1)+((unitWritten X i π).length 1+1) : ℕ) : ℤ)+2-
      (2*(rowCard (unitWritten X i π).length (unitWritten X i π).raw : ℤ)+
        (circleCard (unitWritten X i π).length (unitWritten X i π).raw : ℤ)) =
    2*((((X.length 0+1)+(X.length 1+1) : ℕ)) : ℤ)+2-
      (2*(rowCard X.length X.raw : ℤ)+(circleCard X.length X.raw : ℤ))
  rw [hr,hc,hl]
  push_cast
  omega
end OwnGeneratedDeficit

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end

/-! ## `trace_flat_clean_numeric_stream` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {N d m : ℕ}

/-- The true new unit is appended at its strand's last intrinsic ordinal.
Old ordinals are unchanged; π is the actual writer letter. -/
private noncomputable def writerFreshDataEquiv (X : State N) (i : Fin N)
    (π : Equiv.Perm (Fin 2)) :
    ((IntrinsicUnit X  →  Fresh d m) × Fresh d m) ≃
      (IntrinsicUnit (unitWritten X i π)  →  Fresh d m) where
  toFun p z := match (writeUnitEquiv X i π).symm z with
    | .inl w => p.1 w
    | .inr _ => p.2
  invFun p := (fun z => p (writeOldUnit X i π z),p (writeNewUnit X i π))
  left_inv p := by
    apply Prod.ext
    · funext z
      change (match (writeUnitEquiv X i π).symm
        (writeUnitEquiv X i π (.inl z)) with | .inl w => p.1 w | .inr _ => p.2) = p.1 z
      rw [Equiv.symm_apply_apply]
    · change (match (writeUnitEquiv X i π).symm
        (writeUnitEquiv X i π (.inr (0 : Fin 1))) with | .inl w => p.1 w | .inr _ => p.2) = p.2
      rw [Equiv.symm_apply_apply]
  right_inv p := by
    funext z
    obtain ⟨w,rfl⟩ := (writeUnitEquiv X i π).surjective z
    cases w with
    | inl w =>
      change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inl w)) with
        | .inl z => p (writeOldUnit X i π z)
        | .inr _ => p (writeNewUnit X i π)) = p (writeOldUnit X i π w)
      rw [Equiv.symm_apply_apply]
    | inr w =>
      have hw : w = (0 : Fin 1) := Subsingleton.elim _ _
      subst w
      change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inr (0 : Fin 1))) with
        | .inl z => p (writeOldUnit X i π z)
        | .inr _ => p (writeNewUnit X i π)) = p (writeNewUnit X i π)
      rw [Equiv.symm_apply_apply]

private noncomputable def terminalNumericEquiv (T : State N) (hz : ∀i,T.units i = 0) :
    Numeric T d m ≃ Numeric T d m × (IntrinsicUnit T  →  Fresh d m) where
  toFun Y := (Y,fun z => False.elim ((Nat.not_lt_zero z.2.val)
    (lt_of_lt_of_eq z.2.isLt (hz z.1))))
  invFun Y := Y.1
  left_inv Y := rfl
  right_inv Y := by
    apply Prod.ext
    · rfl
    · funext z
      exact False.elim ((Nat.not_lt_zero z.2.val)
        (lt_of_lt_of_eq z.2.isLt (hz z.1)))

/-- A Prop-valued induction proves existence of a WHOLE numerical inverse.
The local step transports both old and fresh data together. -/
theorem relation_numericProduct_nonempty {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    Nonempty (Numeric X d m ≃ Numeric T d m × (IntrinsicUnit X  →  Fresh d m)) := by
  induction h with
  | nil hz => exact ⟨terminalNumericEquiv T hz⟩
  | cons i π L a h hbefore ih =>
    obtain ⟨E⟩ := ih
    change Nonempty (Numeric (unitWritten a.val i π) d m ≃
      Numeric T d m × (IntrinsicUnit (unitWritten a.val i π)  →  Fresh d m))
    exact ⟨(unitEquiv_numericProductEquiv a.val i π).trans
      ((Equiv.prodCongr E (Equiv.refl (Fresh d m))).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl (Numeric T d m))
            (writerFreshDataEquiv a.val i π))))⟩

/-- One complete package choice, after actual Relation existence. No
history or properness field is added to State. -/
noncomputable def relationNumericProductEquiv {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    Numeric X d m ≃ Numeric T d m × (IntrinsicUnit X  →  Fresh d m) :=
  Classical.choice (relation_numericProduct_nonempty h)

theorem relation_held {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X)
    (a a' : SourceFactor) : Held X a a'  ↔  Held T a a' := by
  have he := h.invariant (fun Z => Held Z a a')
    (fun i π z => propext (unitEquiv_held_iff z.val i π a a'))
  exact ⟨Eq.mp he,Eq.mpr he⟩

/-- OPEN leading preservation consumes the genuine upper numerical
witness. Its lower projection supplies the actual old proper pair data. -/
theorem relation_numeric_and_noLeading {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X)
    (hnum : Nonempty (Numeric X d m)) :
    Nonempty (Numeric T d m) ∧
      (AllNoLeading sourceDegree X.length X.raw  ↔  AllNoLeading sourceDegree T.length T.raw) := by
  revert hnum
  induction h with
  | nil hz => intro hnum; exact ⟨hnum,Iff.rfl⟩
  | cons i π L a h hbefore ih =>
    rintro ⟨Y⟩
    let Y0 := (unitEquiv_numericProductEquiv a.val i π Y).1
    have h0 := ih ⟨Y0⟩
    exact ⟨h0.1,(unitEquiv_allNoLeading_iff_of_numeric a.val i π Y).trans h0.2⟩

/-- The actual original-copy crossing count depends on the complete
stream length profile, not on letters, fresh labels or their coincidences. -/
theorem relation_A {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    A X = A T + 4 * (∑i : Fin N,if T.source i  ≠  T.target i then (L i).length else 0) := by
  have he := h.degree A (fun Z i => if Z.source i  ≠  Z.target i then 4 else 0)
    (fun i π a => unitEquiv_A a.val i π)
    (fun i π a j => by
      change (if ((unitEquiv i) (π,a.val)).val.source j ≠
        ((unitEquiv i) (π,a.val)).val.target j then 4 else 0) = _
      rw [unitEquiv_source,unitEquiv_target])
  apply he.trans
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if T.source i ≠ T.target i then 4 else 0)*(L i).length =
    4*(if T.source i ≠ T.target i then (L i).length else 0)
  split_ifs <;> omega


/-- The terminal uses its OWN actual generated class deficit. -/
theorem relation_deficit {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    Deficit X = Deficit T :=
  h.invariant Deficit (fun i π a => unitEquiv_deficit a.val i π)

abbrev StreamCode (N : ℕ) :=
  {T : State N // ∀i,T.units i = 0} × (Fin N  →  List (Equiv.Perm (Fin 2)))
abbrev StreamUnit (c : StreamCode N) := Σi : Fin N,Fin (c.2 i).length

private noncomputable def intrinsicStreamIndexEquiv (X : State N) :
    IntrinsicUnit X ≃ StreamUnit (cleanStreamEquiv X) :=
  Equiv.sigmaCongrRight (fun i => finCongr (cleanStreamEquiv_units X i))

/-- Every original proper numerical label is split on the canonical
actual terminal and actual chronological unit coordinates. -/
noncomputable def cleanStream_numericProductEquiv (X : State N) :
    Numeric X d m ≃ Numeric (cleanStreamEquiv X).1.val d m ×
      (StreamUnit (cleanStreamEquiv X)  →  Fresh d m) :=
  (relationNumericProductEquiv ((cleanStripSystem (r:=sourceDegree)
    (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)).trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.arrowCongr (intrinsicStreamIndexEquiv X) (Equiv.refl _)))

/-- Genuine whole-family inverse. This is not a product rule assumed
for a terminal kernel: it reindexes every original proper labeling. -/
noncomputable def cleanStream_numericFamilyEquiv :
    (ΣX : State N,Numeric X d m) ≃
      Σc : StreamCode N,Numeric c.1.val d m × (StreamUnit c  →  Fresh d m) :=
  Equiv.sigmaCongr cleanStreamEquiv (fun X => cleanStream_numericProductEquiv X)

@[simp] theorem cleanStream_numericFamilyEquiv_code (p : ΣX : State N,Numeric X d m) :
    (cleanStream_numericFamilyEquiv p).1 = cleanStreamEquiv p.1 := rfl

/-- The complete held/leading domain is equivalent in BOTH directions
on actual proper fibers. Empty fibers are not asserted nonempty. -/
noncomputable def cleanStream_numericHeldLeadingFamilyEquiv (a a' : SourceFactor) :
    {p : ΣX : State N,Numeric X d m // Held p.1 a a' ∧
      AllNoLeading sourceDegree p.1.length p.1.raw} ≃
    {p : Σc : StreamCode N,Numeric c.1.val d m × (StreamUnit c  →  Fresh d m) //
      Held p.1.1.val a a' ∧ AllNoLeading sourceDegree p.1.1.val.length p.1.1.val.raw} :=
  Equiv.subtypeEquiv cleanStream_numericFamilyEquiv (fun p => by
    let h := (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation p.1
    have hn := (relation_numeric_and_noLeading h ⟨p.2⟩).2
    change (Held p.1 a a' ∧ AllNoLeading sourceDegree p.1.length p.1.raw)  ↔ 
      (Held (cleanStreamEquiv p.1).1.val a a' ∧
        AllNoLeading sourceDegree (cleanStreamEquiv p.1).1.val.length (cleanStreamEquiv p.1).1.val.raw)
    exact and_congr (relation_held h a a') hn)

theorem cleanStream_A (X : State N) :
    A X = A (cleanStreamEquiv X).1.val +
      4 * (∑i : Fin N,if (cleanStreamEquiv X).1.val.source i  ≠ 
        (cleanStreamEquiv X).1.val.target i then ((cleanStreamEquiv X).2 i).length else 0) :=
  relation_A ((cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)

/-- The held ORIGINAL cross source pair certifies the terminal anchor is
positive, hence the exact profile reciprocal is at most one. -/
theorem cleanStream_terminal_A_pos (X : State N) (u v : Fin 4)
    (h : Held X (0,u) (1,v)) : 0 < A (cleanStreamEquiv X).1.val := by
  let T := (cleanStreamEquiv X).1.val
  have ht : Held T (0,u) (1,v) := (relation_held
    ((cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)
      (0,u) (1,v)).mp h
  have hp := actualA_pos_of_held_source_mate T.length (fun b => Fin.last (T.length b)) T.raw u v ht
  rw [actualA_rawSumChart] at hp
  exact hp


theorem cleanStream_deficit (X : State N) : Deficit X = Deficit (cleanStreamEquiv X).1.val :=
  relation_deficit ((cleanStripSystem (r:=sourceDegree)
    (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)

section ActualFiniteProfile
noncomputable local instance numericStream78FixedStateFintype (l : Fin 2  →  ℕ) :
    Fintype {X : State N // X.length = l} := Fintype.ofFinite _
noncomputable local instance numericStream78ProfileCodeFintype (l : Fin 2  →  ℕ) :
    Fintype {c : StreamCode N // cleanStreamProfile c = l} := Fintype.ofFinite _
noncomputable local instance numericStream78ProperFintype (X : State N) (d m : ℕ) :
    Fintype (Numeric X d m) := Fintype.ofFinite _

private noncomputable def fixedProfileNumericFiberEquiv (l : Fin 2  →  ℕ)
    (X : {X : State N // X.length = l}) :
    Numeric X.val d m ≃
      Numeric (cleanStreamEquiv_fixedLength l X).val.1.val d m ×
        (StreamUnit (cleanStreamEquiv_fixedLength l X).val  →  Fresh d m) :=
  cleanStream_numericProductEquiv X.val

/-- The full bounded ORIGINAL profile fiber, retaining a shared stream
at both true source/target copies and OPEN multiplicity two. -/
noncomputable def fixedProfileNumericFamilyEquiv (l : Fin 2  →  ℕ) :
    (ΣX : {X : State N // X.length = l},Numeric X.val d m) ≃
      Σc : {c : StreamCode N // cleanStreamProfile c = l},
        Numeric c.val.1.val d m × (StreamUnit c.val  →  Fresh d m) :=
  Equiv.sigmaCongr (cleanStreamEquiv_fixedLength l) (fixedProfileNumericFiberEquiv l)

@[simp] theorem fixedProfileNumericFamilyEquiv_code (l : Fin 2  →  ℕ)
    (p : ΣX : {X : State N // X.length = l},Numeric X.val d m) :
    (fixedProfileNumericFamilyEquiv l p).1 = cleanStreamEquiv_fixedLength l p.1 := rfl

theorem relation_numeric_card {T X : State N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).Relation T L X) :
    Nat.card (Numeric X d m) = Nat.card (Numeric T d m) *
      ∏i : Fin N,(Nat.card (Fresh d m))^(L i).length :=
  h.weight (fun Z => Nat.card (Numeric Z d m)) (fun _ _ => Nat.card (Fresh d m))
    (fun i π a => (Nat.card_congr (unitEquiv_numericProductEquiv a.val i π)).trans
      (Nat.card_prod _ _))
    (fun _ _ _ _ => rfl)

theorem cleanStream_numeric_card (X : State N) :
    Nat.card (Numeric X d m) = Nat.card (Numeric (cleanStreamEquiv X).1.val d m) *
      ∏i : Fin N,(Nat.card (Fresh d m))^((cleanStreamEquiv X).2 i).length :=
  relation_numeric_card ((cleanStripSystem (r:=sourceDegree)
    (α:=sourceAttachment) (N:=N)).encodeEquiv_relation X)

/-- Arbitrary signed values are reindexed on the COMPLETE actual finite
family. This retains all letters and all old/fresh numerical labels. -/
theorem sum_fixedProfile_numericFamily (l : Fin 2  →  ℕ)
    (F : (Σc : {c : StreamCode N // cleanStreamProfile c = l},
      Numeric c.val.1.val d m × (StreamUnit c.val  →  Fresh d m))  →  ℝ) :
    (∑p : ΣX : {X : State N // X.length = l},Numeric X.val d m,
      F (fixedProfileNumericFamilyEquiv l p)) =
    ∑p : Σc : {c : StreamCode N // cleanStreamProfile c = l},
      Numeric c.val.1.val d m × (StreamUnit c.val  →  Fresh d m),F p :=
  (fixedProfileNumericFamilyEquiv l).sum_comp F

/-- The genuine held/leading restriction is compared before summing any
palette. No arbitrary word-dependent mask has been discarded. -/
theorem sum_fixedProfile_numericHeldLeading (l : Fin 2  →  ℕ)
    (a a' : SourceFactor)
    (F : {c : StreamCode N // cleanStreamProfile c = l}  →  ℝ) :
    (∑p : ΣX : {X : State N // X.length = l},Numeric X.val d m,
      if Held p.1.val a a' ∧ AllNoLeading sourceDegree p.1.val.length p.1.val.raw
      then F (cleanStreamEquiv_fixedLength l p.1) else 0) =
    ∑p : Σc : {c : StreamCode N // cleanStreamProfile c = l},
      Numeric c.val.1.val d m × (StreamUnit c.val  →  Fresh d m),
      if Held p.1.val.1.val a a' ∧
        AllNoLeading sourceDegree p.1.val.1.val.length p.1.val.1.val.raw
      then F p.1 else 0 := by
  have he := (fixedProfileNumericFamilyEquiv (d:=d) (m:=m) l).sum_comp
    (fun p => if Held p.1.val.1.val a a' ∧
      AllNoLeading sourceDegree p.1.val.1.val.length p.1.val.1.val.raw then F p.1 else 0)
  apply Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro p _
  let h := (cleanStripSystem (r:=sourceDegree) (α:=sourceAttachment) (N:=N)).encodeEquiv_relation p.1.val
  have hg := and_congr (relation_held h a a')
    (relation_numeric_and_noLeading h ⟨p.2⟩).2
  change (Held p.1.val a a' ∧ AllNoLeading sourceDegree p.1.val.length p.1.val.raw) ↔
    (Held (cleanStreamEquiv p.1.val).1.val a a' ∧
      AllNoLeading sourceDegree (cleanStreamEquiv p.1.val).1.val.length
        (cleanStreamEquiv p.1.val).1.val.raw) at hg
  change (if Held p.1.val a a' ∧
      AllNoLeading sourceDegree p.1.val.length p.1.val.raw
    then F (cleanStreamEquiv_fixedLength l p.1) else 0) =
    if Held (cleanStreamEquiv p.1.val).1.val a a' ∧
      AllNoLeading sourceDegree (cleanStreamEquiv p.1.val).1.val.length
        (cleanStreamEquiv p.1.val).1.val.raw
    then F (cleanStreamEquiv_fixedLength l p.1) else 0
  by_cases hp : Held p.1.val a a' ∧ AllNoLeading sourceDegree p.1.val.length p.1.val.raw
  · rw [ite_eq_left hp,ite_eq_left (hg.mp hp)]
  · rw [ite_eq_right hp,ite_eq_right (fun hq => hp (hg.mpr hq))]
end ActualFiniteProfile

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric

end
