import graph.offdiag.schur.endpoint.open_clean_numeric_gates
import graph.offdiag.schur.endpoint.distinct_clean_numeric_gates
import graph.offdiag.schur.endpoint.reduced_terminal_bound
import graph.multi.walk.clean.full_signed_family
import graph.vertical.root.pair.full_no_leading_domain
import graph.offdiag.gram.two.trace_flat_clean_numeric
import graph.offdiag.gram.finite.leading
import graph.offdiag.schur.source.clean_numeric_state
import graph.offdiag.gram.two.trace_reduced_flat_residual_mass

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_terminal_transfer`: The original actual numerical palette, centering gate, all-path leading gate and OWN sector deficit are compared along the SAME genuine clean-strip relation. No PT-cost invariance, new State field, te
- `clean_stream_signed_mass`: Exact ORIGINAL signed sector mass, including its unchanged inactive-projector sign, is factored along the SAME actual clean-strip relation. No multiplicative-weight field is assumed. The local mass la
-/

/-! ## `clean_terminal_transfer` -/

section

/-! The original actual numerical palette,
centering gate, all-path leading gate and OWN sector deficit are compared
along the SAME genuine clean-strip relation. No PT-cost invariance, new
State field, terminal eligibility premise or arbitrary global chart is
used. The four local chart maps are the checked actual endpoint maps. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open SchurSourcePhysical.Stationary (setLength)
open SchurSourcePhysical.TwoWalk (setLengths)
variable {j N d m : ℕ}

abbrev State (j N : ℕ) :=
  RawCleanUnitState (endpointSourceDegree j) (endpointSourceAttachment j) N

noncomputable def nativeRaw (L : Fin j → ℕ)
    (P : MultiWalkSource.RawPairing (endpointSourceDegree j) L) : SchurEndpointRawPairing L :=
  (multiWalkRawEquiv L).symm P

abbrev Numeric (X : State j N) (S : Finset (Fin j)) (d m : ℕ) :=
  NumericSectorLabels (nativeRaw X.length X.raw) S d m
noncomputable def Cross (X : State j N) : Prop :=
  EverySchurEndpointGroupCrosses (nativeRaw X.length X.raw)
noncomputable def Deficit (X : State j N) (S : Finset (Fin j)) : ℤ :=
  endpointSectorTraceDeficit (nativeRaw X.length X.raw) S

private noncomputable def numericRawEqEquiv {L : Fin j → ℕ}
    {P Q : SchurEndpointRawPairing L} (h : P=Q) (S : Finset (Fin j)) :
    NumericSectorLabels P S d m ≃ NumericSectorLabels Q S d m := by
  cases h
  exact Equiv.refl _

private noncomputable def numericLengthCastEquiv {L K : Fin j → ℕ}
    (h : L=K) (P : MultiWalkSource.RawPairing (endpointSourceDegree j) L)
    (S : Finset (Fin j)) :
    NumericSectorLabels (nativeRaw K (rawLengthCast (endpointSourceDegree j) h P)) S d m ≃
      NumericSectorLabels (nativeRaw L P) S d m := by
  cases h
  exact Equiv.refl _

private theorem cross_lengthCast {L K : Fin j → ℕ} (h : L=K)
    (P : MultiWalkSource.RawPairing (endpointSourceDegree j) L) :
    EverySchurEndpointGroupCrosses
      (nativeRaw K (rawLengthCast (endpointSourceDegree j) h P)) ↔
        EverySchurEndpointGroupCrosses (nativeRaw L P) := by
  cases h
  rfl

private theorem deficit_lengthCast {L K : Fin j → ℕ} (h : L=K)
    (P : MultiWalkSource.RawPairing (endpointSourceDegree j) L) (S : Finset (Fin j)) :
    endpointSectorTraceDeficit
      (nativeRaw K (rawLengthCast (endpointSourceDegree j) h P)) S=
        endpointSectorTraceDeficit (nativeRaw L P) S := by
  cases h
  rfl

private theorem native_openChart (L : Fin j → ℕ) (b : Fin j) (n : ℕ)
    (P : StationaryGramSource.RawPairing (EndpointInterior.retainedDegree L b) n) :
    nativeRaw (setLength L b n)
      (MultiWalkSource.OpenClean.rawPairingEquiv (endpointSourceDegree j) L b n P)=
        EndpointInterior.rawChart L b n P := by
  calc
    _=(multiWalkRawEquiv (setLength L b n)).symm
        (multiWalkRawEquiv (setLength L b n) (EndpointInterior.rawChart L b n P)) :=
      congrArg (multiWalkRawEquiv (setLength L b n)).symm
        (EndpointInterior.multiWalk_rawChart L b n P).symm
    _=_ := (multiWalkRawEquiv (setLength L b n)).symm_apply_apply _

private theorem native_twoChart (L : Fin j → ℕ) (b c : Fin j) (hbc : b≠c)
    (n k : ℕ) (P : StationaryTwoWalkSource.RawPairing
      (EndpointTwoSelected.retainedDegree L b c) n k) :
    nativeRaw (setLengths L b c n k)
      (MultiWalkSource.TwoWalk.rawPairingEquiv (endpointSourceDegree j) L b c hbc n k P)=
        EndpointTwoSelected.rawChart L b c hbc n k P := by
  calc
    _=(multiWalkRawEquiv (setLengths L b c n k)).symm
        (multiWalkRawEquiv (setLengths L b c n k)
          (EndpointTwoSelected.rawChart L b c hbc n k P)) :=
      congrArg (multiWalkRawEquiv (setLengths L b c n k)).symm
        (EndpointTwoSelected.multiWalk_rawChart L b c hbc n k P).symm
    _=_ := (multiWalkRawEquiv (setLengths L b c n k)).symm_apply_apply _

section ActualOpen
variable (X : State j N) (i : Fin N) (hs : X.source i=X.target i)
local notation "r" => endpointSourceDegree j
local notation "α" => endpointSourceAttachment j
local notation "b" => openWriterCopy X i
local notation "n" => X.length b
local notation "A" => cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "P" => cleanActiveOpenWriterRaw r α X.length X.raw X.labels i
local notation "hp" => cleanActiveOpenWriter_crossing r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "low" => setLength X.length b n
local notation "anchor" => cleanActiveOpenWriterNormalizedAnchor r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "ha" => cleanActiveOpenWriterNormalizedAnchor_selected r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
local notation "hrows" => cleanActiveOpenWriter_rows r α X.length X.raw X.labels i (openWriterCopyEq X i hs) X.rows

private theorem open_base_nativeRaw :
    EndpointInterior.rawChart X.length b n P=
      nativeRaw low (rawLengthCast r (setLength_current X.length b) X.raw) :=
  (native_openChart X.length b n P).symm.trans
    (congrArg (nativeRaw low)
      (cleanActiveOpenWriterRaw_eq r α X.length X.raw X.labels i).symm)

private theorem open_written_raw (π : Equiv.Perm (Fin 2)) :
    (writeOpen X i hs π).raw=
      MultiWalkSource.OpenClean.rawPairingEquiv r X.length b (n+2)
        (StationaryGramSource.OpenClean.cleanRawInsert
          (EndpointInterior.retainedDegree X.length b) (A).layout (A).side π P) := by
  let E0 := MultiWalkSource.OpenClean.rawPairingEquiv r X.length b n
  let E1 := MultiWalkSource.OpenClean.rawPairingEquiv r X.length b (n+2)
  change E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (EndpointInterior.retainedDegree X.length b) (A).layout (A).side π (E0.symm (E0 P)))=_
  exact congrArg (fun Q => E1 (StationaryGramSource.OpenClean.cleanRawInsert
    (EndpointInterior.retainedDegree X.length b) (A).layout (A).side π Q)) (E0.symm_apply_apply P)

private theorem open_written_nativeRaw (π : Equiv.Perm (Fin 2)) :
    nativeRaw (writeOpen X i hs π).length (writeOpen X i hs π).raw=
      EndpointOpen.rawInsert X.length b A π P :=
  (congrArg (nativeRaw (setLength X.length b (n+2))) (open_written_raw X i hs π)).trans
    (native_openChart X.length b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert
        (EndpointInterior.retainedDegree X.length b) (A).layout (A).side π P))

/-- The old numerical word is the actual input state, including all
original samples and the same active projector S. -/
private noncomputable def open_base_numericEquiv (S : Finset (Fin j)) :
    NumericSectorLabels (EndpointInterior.rawChart X.length b n P) S d m ≃ Numeric X S d m :=
  (numericRawEqEquiv (open_base_nativeRaw X i) S).trans
    (numericLengthCastEquiv (setLength_current X.length b) X.raw S)

noncomputable def writeOpen_numericProductEquiv (S : Finset (Fin j)) (π : Equiv.Perm (Fin 2)) :
    Numeric (writeOpen X i hs π) S d m ≃ Numeric X S d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m :=
  (numericRawEqEquiv (open_written_nativeRaw X i hs π) S).trans
    ((EndpointOpen.cleanNumericLabelProductEquiv X.length b S A π P hp).trans
      (Equiv.prodCongr (open_base_numericEquiv X i S) (Equiv.refl _)))

theorem writeOpen_cross_iff (π : Equiv.Perm (Fin 2)) :
    Cross (writeOpen X i hs π) ↔ Cross X := by
  change EverySchurEndpointGroupCrosses
    (nativeRaw (writeOpen X i hs π).length (writeOpen X i hs π).raw) ↔ _
  rw [open_written_nativeRaw]
  have hl : EverySchurEndpointGroupCrosses (EndpointInterior.rawChart X.length b n P) ↔ Cross X := by
    rw [open_base_nativeRaw]
    exact cross_lengthCast (setLength_current X.length b) X.raw
  exact (EndpointOpen.clean_everyCross_iff X.length b A π P).trans hl

/-- For every actual upper numerical witness, its projected lower word
supplies both genuine properness certificates used by the selected OPEN
leading theorem. Distinct gaps come from the actual State.rows/anchor. -/
theorem writeOpen_allNoLeading_iff_of_numeric
    (S : Finset (Fin j)) (π : Equiv.Perm (Fin 2))
    (Y : Numeric (writeOpen X i hs π) S d m) :
    AllNoLeading r (writeOpen X i hs π).length (writeOpen X i hs π).raw ↔
      AllNoLeading r X.length X.raw := by
  let Y0 := numericRawEqEquiv (open_written_nativeRaw X i hs π) S Y
  let X0 := EndpointOpen.cleanOldNumeric X.length b S A π P hp Y0
  have h := EndpointOpen.clean_allNoLeading_iff X.length b S A π P hp hrows
    (anchor 0) (ha 0) X0 Y0
  have hu : multiWalkRawEquiv (setLength X.length b (n+2))
      (EndpointOpen.rawInsert X.length b A π P)=(writeOpen X i hs π).raw := by
    calc
      _=multiWalkRawEquiv (writeOpen X i hs π).length
          (nativeRaw (writeOpen X i hs π).length (writeOpen X i hs π).raw) :=
        congrArg (multiWalkRawEquiv (setLength X.length b (n+2)))
          (open_written_nativeRaw X i hs π).symm
      _=_ := (multiWalkRawEquiv _).apply_symm_apply _
  have hl : multiWalkRawEquiv low (EndpointInterior.rawChart X.length b n P)=
      rawLengthCast r (setLength_current X.length b) X.raw := by
    calc
      _=multiWalkRawEquiv low (nativeRaw low
          (rawLengthCast r (setLength_current X.length b) X.raw)) :=
        congrArg (multiWalkRawEquiv low) (open_base_nativeRaw X i)
      _=_ := (multiWalkRawEquiv _).apply_symm_apply _
  have hh := ((congrArg (AllNoLeading r (setLength X.length b (n+2))) hu).to_iff).symm.trans
    (h.trans ((congrArg (AllNoLeading r low) hl).to_iff))
  exact hh.trans (allNoLeading_lengthCast_iff r (setLength_current X.length b) X.raw)

theorem writeOpen_deficit (S : Finset (Fin j)) (π : Equiv.Perm (Fin 2)) :
    Deficit (writeOpen X i hs π) S=Deficit X S := by
  calc
    _=endpointSectorTraceDeficit (EndpointOpen.rawInsert X.length b A π P) S :=
      congrArg (fun Q=>endpointSectorTraceDeficit Q S) (open_written_nativeRaw X i hs π)
    _=endpointSectorTraceDeficit (EndpointInterior.rawChart X.length b n P) S :=
      EndpointOpen.clean_endpointSectorTraceDeficit X.length b S A π P hp
    _=endpointSectorTraceDeficit
        (nativeRaw low (rawLengthCast r (setLength_current X.length b) X.raw)) S :=
      congrArg (fun Q=>endpointSectorTraceDeficit Q S) (open_base_nativeRaw X i)
    _=_ := deficit_lengthCast (setLength_current X.length b) X.raw S
end ActualOpen

section ActualDistinct
variable (X : State j N) (i : Fin N) (hne : X.DistinctAt i)
local notation "r" => endpointSourceDegree j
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
local notation "low" => distinctBaseLength X i

private theorem distinct_base_nativeRaw :
    EndpointTwoSelected.rawChart X.length b c hbc n k P=
      nativeRaw low (rawLengthCast r (distinctBaseLength_eq X i).symm X.raw) :=
  (native_twoChart X.length b c hbc n k P).symm.trans
    (congrArg (nativeRaw low) (distinctBaseRaw_eq X i hne))

private theorem distinct_written_raw (π : Equiv.Perm (Fin 2)) :
    (distinctWrite X i hne π).raw=
      MultiWalkSource.TwoWalk.rawPairingEquiv r X.length b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (EndpointTwoSelected.retainedDegree X.length b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P) := by
  let E0 := MultiWalkSource.TwoWalk.rawPairingEquiv r X.length b c hbc n k
  let E1 := MultiWalkSource.TwoWalk.rawPairingEquiv r X.length b c hbc (n+1) (k+1)
  change E1 (StationaryTwoWalkSource.rawInsert (EndpointTwoSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π (E0.symm (E0 P)))=_
  exact congrArg (fun Q => E1 (StationaryTwoWalkSource.rawInsert
    (EndpointTwoSelected.retainedDegree X.length b c)
    (StationaryTwoWalkSource.endpointIndex e (side 0))
    (StationaryTwoWalkSource.endpointIndex f (side 1)) side π Q)) (E0.symm_apply_apply P)

private theorem distinct_written_nativeRaw (π : Equiv.Perm (Fin 2)) :
    nativeRaw (distinctWrite X i hne π).length (distinctWrite X i hne π).raw=
      EndpointDistinct.rawInsert X.length b c hbc e f side π P :=
  (congrArg (nativeRaw (setLengths X.length b c (n+1) (k+1)))
    (distinct_written_raw X i hne π)).trans
      (native_twoChart X.length b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (EndpointTwoSelected.retainedDegree X.length b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P))

private noncomputable def distinct_base_numericEquiv (S : Finset (Fin j)) :
    NumericSectorLabels (EndpointTwoSelected.rawChart X.length b c hbc n k P) S d m ≃
      Numeric X S d m :=
  (numericRawEqEquiv (distinct_base_nativeRaw X i hne) S).trans
    (numericLengthCastEquiv (distinctBaseLength_eq X i).symm X.raw S)

noncomputable def distinctWrite_numericProductEquiv
    (S : Finset (Fin j)) (π : Equiv.Perm (Fin 2)) :
    Numeric (distinctWrite X i hne π) S d m ≃ Numeric X S d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m :=
  (numericRawEqEquiv (distinct_written_nativeRaw X i hne π) S).trans
    ((EndpointDistinct.cleanNumericLabelProductEquiv X.length b c hbc S e f side π P hp).trans
      (Equiv.prodCongr (distinct_base_numericEquiv X i hne S) (Equiv.refl _)))

theorem distinctWrite_cross_iff (π : Equiv.Perm (Fin 2)) :
    Cross (distinctWrite X i hne π) ↔ Cross X := by
  change EverySchurEndpointGroupCrosses
    (nativeRaw (distinctWrite X i hne π).length (distinctWrite X i hne π).raw) ↔ _
  rw [distinct_written_nativeRaw]
  have hl : EverySchurEndpointGroupCrosses
      (EndpointTwoSelected.rawChart X.length b c hbc n k P) ↔ Cross X := by
    rw [distinct_base_nativeRaw]
    exact cross_lengthCast (distinctBaseLength_eq X i).symm X.raw
  exact (EndpointDistinct.clean_everyCross_iff X.length b c hbc e f side π P).trans hl

theorem distinctWrite_allNoLeading_iff (π : Equiv.Perm (Fin 2)) :
    AllNoLeading r (distinctWrite X i hne π).length (distinctWrite X i hne π).raw ↔
      AllNoLeading r X.length X.raw := by
  have h := EndpointDistinct.clean_allNoLeading_iff X.length b c hbc e f side π P hp
  have hu : multiWalkRawEquiv (setLengths X.length b c (n+1) (k+1))
      (EndpointDistinct.rawInsert X.length b c hbc e f side π P)=
        (distinctWrite X i hne π).raw := by
    calc
      _=multiWalkRawEquiv (distinctWrite X i hne π).length
          (nativeRaw (distinctWrite X i hne π).length (distinctWrite X i hne π).raw) :=
        congrArg (multiWalkRawEquiv (setLengths X.length b c (n+1) (k+1)))
          (distinct_written_nativeRaw X i hne π).symm
      _=_ := (multiWalkRawEquiv _).apply_symm_apply _
  have hl : multiWalkRawEquiv low (EndpointTwoSelected.rawChart X.length b c hbc n k P)=
      rawLengthCast r (distinctBaseLength_eq X i).symm X.raw := by
    calc
      _=multiWalkRawEquiv low (nativeRaw low
          (rawLengthCast r (distinctBaseLength_eq X i).symm X.raw)) :=
        congrArg (multiWalkRawEquiv low) (distinct_base_nativeRaw X i hne)
      _=_ := (multiWalkRawEquiv _).apply_symm_apply _
  have hh := ((congrArg (AllNoLeading r (setLengths X.length b c (n+1) (k+1))) hu).to_iff).symm.trans
    (h.trans ((congrArg (AllNoLeading r low) hl).to_iff))
  exact hh.trans (allNoLeading_lengthCast_iff r (distinctBaseLength_eq X i).symm X.raw)

theorem distinctWrite_deficit (S : Finset (Fin j)) (π : Equiv.Perm (Fin 2)) :
    Deficit (distinctWrite X i hne π) S=Deficit X S := by
  calc
    _=endpointSectorTraceDeficit (EndpointDistinct.rawInsert X.length b c hbc e f side π P) S :=
      congrArg (fun Q=>endpointSectorTraceDeficit Q S) (distinct_written_nativeRaw X i hne π)
    _=endpointSectorTraceDeficit (EndpointTwoSelected.rawChart X.length b c hbc n k P) S :=
      EndpointDistinct.clean_endpointSectorTraceDeficit X.length b c hbc S e f side π P hp
    _=endpointSectorTraceDeficit
        (nativeRaw low (rawLengthCast r (distinctBaseLength_eq X i).symm X.raw)) S :=
      congrArg (fun Q=>endpointSectorTraceDeficit Q S) (distinct_base_nativeRaw X i hne)
    _=_ := deficit_lengthCast (distinctBaseLength_eq X i).symm X.raw S
end ActualDistinct

section ActualUnit
noncomputable def unitEquiv_numericProductEquiv
    (X : State j N) (S : Finset (Fin j)) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Numeric ((unitEquiv i) (π,X)).val S d m ≃ Numeric X S d m × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_numericProductEquiv X i h S π
  · have hs : X.source i=X.target i := not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_numericProductEquiv X i hs S π

noncomputable def unitEquiv_oldNumeric
    (X : State j N) (S : Finset (Fin j)) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (Y : Numeric ((unitEquiv i) (π,X)).val S d m) : Numeric X S d m :=
  (unitEquiv_numericProductEquiv X S i π Y).1

theorem unitEquiv_numeric_card
    (X : State j N) (S : Finset (Fin j)) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Nat.card (Numeric ((unitEquiv i) (π,X)).val S d m)=
      Nat.card (Numeric X S d m)*Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) := by
  rw [Nat.card_congr (unitEquiv_numericProductEquiv X S i π),Nat.card_prod]

theorem unitEquiv_cross_iff (X : State j N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Cross ((unitEquiv i) (π,X)).val ↔ Cross X := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_cross_iff X i h π
  · have hs : X.source i=X.target i := not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_cross_iff X i hs π

theorem unitEquiv_allNoLeading_iff_of_numeric
    (X : State j N) (S : Finset (Fin j)) (i : Fin N) (π : Equiv.Perm (Fin 2))
    (Y : Numeric ((unitEquiv i) (π,X)).val S d m) :
    AllNoLeading (endpointSourceDegree j) ((unitEquiv i) (π,X)).val.length
      ((unitEquiv i) (π,X)).val.raw ↔
        AllNoLeading (endpointSourceDegree j) X.length X.raw := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_allNoLeading_iff X i h π
  · have hs : X.source i=X.target i := not_not.mp h
    have hy : Numeric (writeOpen X i hs π) S d m := by
      rw [unitEquiv_apply_same i π X hs] at Y
      exact Y
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_allNoLeading_iff_of_numeric X i hs S π hy

theorem unitEquiv_deficit (X : State j N) (S : Finset (Fin j))
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Deficit ((unitEquiv i) (π,X)).val S=Deficit X S := by
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_deficit X i h S π
  · have hs : X.source i=X.target i := not_not.mp h
    rw [unitEquiv_apply_same i π X hs]
    exact writeOpen_deficit X i hs S π
end ActualUnit

section SameActualRelation
/-- Same actual relation, not a separately chosen reduction history. The
numerical projection and leading iff are followed down every real step. -/
theorem relation_numeric_and_noLeading
    (S : Finset (Fin j)) {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X)
    (hnum : Nonempty (Numeric X S d m)) :
    Nonempty (Numeric T S d m) ∧
      (AllNoLeading (endpointSourceDegree j) X.length X.raw ↔
        AllNoLeading (endpointSourceDegree j) T.length T.raw) := by
  revert hnum
  induction h with
  | nil hz => intro hnum;exact ⟨hnum,Iff.rfl⟩
  | cons i π L a h hbefore ih =>
    intro hnum
    obtain ⟨Y⟩ := hnum
    let X0 := unitEquiv_oldNumeric a.val S i π Y
    have hn := ih ⟨X0⟩
    exact ⟨hn.1,(unitEquiv_allNoLeading_iff_of_numeric a.val S i π Y).trans hn.2⟩

theorem relation_cross {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X) : Cross X ↔ Cross T := by
  have he := h.invariant (fun Z => Cross Z)
    (fun i π a => propext (unitEquiv_cross_iff a.val i π))
  exact ⟨Eq.mp he,Eq.mpr he⟩

theorem relation_deficit (S : Finset (Fin j)) {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X) : Deficit X S=Deficit T S :=
  h.invariant (fun Z => Deficit Z S) (fun i π a => unitEquiv_deficit a.val S i π)

/-- The complete finite label count along that SAME relation. Every old
numerical label is retained; no factorization is supplied as a premise. -/
theorem relation_numeric_card (S : Finset (Fin j)) {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X) :
    Nat.card (Numeric X S d m)=Nat.card (Numeric T S d m)*
      ∏i : Fin N,(Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m))^(L i).length :=
  h.weight (fun Z => Nat.card (Numeric Z S d m)) (fun _ _ => Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m))
    (fun i π a => unitEquiv_numeric_card a.val S i π) (fun _ _ _ _ => rfl)

/-- Canonical codec terminal, with its OWN numeric witness, genuine
leading gate, row domain and sector deficit. No original t is transported. -/
theorem cleanStream_terminal_own_gates
    (X : State j N) (S : Finset (Fin j))
    (hnum : Nonempty (Numeric X S d m)) (hc : Cross X)
    (hn : AllNoLeading (endpointSourceDegree j) X.length X.raw) :
    let T := (cleanStreamEquiv X).1.val
    Nonempty (Numeric T S d m) ∧ Cross T ∧
      AllNoLeading (endpointSourceDegree j) T.length T.raw ∧
      physicalNoSingletonRows T.length (nativeRaw T.length T.raw) ∧
      Deficit T S=Deficit X S := by
  let rel := (cleanStripSystem (r:=endpointSourceDegree j)
    (α:=endpointSourceAttachment j) (N:=N)).encodeEquiv_relation X
  have hNL := relation_numeric_and_noLeading S rel hnum
  refine ⟨hNL.1,(relation_cross rel).mp hc,hNL.2.mp hn,?_,(relation_deficit S rel).symm⟩
  apply (multiWalk_noSingletonRows_iff _ _).mp
  have hraw : multiWalkRawEquiv (cleanStreamEquiv X).1.val.length
      (nativeRaw (cleanStreamEquiv X).1.val.length (cleanStreamEquiv X).1.val.raw)=
        (cleanStreamEquiv X).1.val.raw := Equiv.apply_symm_apply _ _
  rw [hraw]
  exact (cleanStreamEquiv X).1.val.rows

/-- Exact all-stream finite numerical count specialized to the canonical
actual terminal. This is the real family input, before any analytic bound. -/
theorem cleanStream_numeric_card (X : State j N) (S : Finset (Fin j)) :
    Nat.card (Numeric X S d m)=
      Nat.card (Numeric (cleanStreamEquiv X).1.val S d m)*
        ∏i : Fin N,(Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m))^((cleanStreamEquiv X).2 i).length :=
  relation_numeric_card S
    ((cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).encodeEquiv_relation X)
end SameActualRelation

section OriginalJointProfile
private noncomputable def fixedLengthNumericEquiv
    (l : Fin j → ℕ) (Z : {X : State j N // X.length=l}) (S : Finset (Fin j)) :
    NumericSectorLabels (nativeRaw l (fixedLengthRaw l Z)) S d m ≃ Numeric Z.val S d m := by
  rcases Z with ⟨⟨k,P,E,hrows⟩,hk⟩
  cases hk
  exact Equiv.refl _

private theorem fixedLengthCross_iff
    (l : Fin j → ℕ) (Z : {X : State j N // X.length=l}) :
    EverySchurEndpointGroupCrosses (nativeRaw l (fixedLengthRaw l Z)) ↔ Cross Z.val := by
  rcases Z with ⟨⟨k,P,E,hrows⟩,hk⟩
  cases hk
  rfl

private theorem fixedLengthLeading_iff
    (l : Fin j → ℕ) (Z : {X : State j N // X.length=l}) :
    AllNoLeading (endpointSourceDegree j) l (fixedLengthRaw l Z) ↔
      AllNoLeading (endpointSourceDegree j) Z.val.length Z.val.raw := by
  rcases Z with ⟨⟨k,P,E,hrows⟩,hk⟩
  cases hk
  rfl

private theorem fixedLengthDeficit
    (l : Fin j → ℕ) (Z : {X : State j N // X.length=l}) (S : Finset (Fin j)) :
    endpointSectorTraceDeficit (nativeRaw l (fixedLengthRaw l Z)) S=Deficit Z.val S := by
  rcases Z with ⟨⟨k,P,E,hrows⟩,hk⟩
  cases hk
  rfl

private theorem decode_cleanStream_eq (l : Fin j → ℕ)
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l}) :
    cleanStreamEquiv ((cleanStreamEquiv_fixedLength l).symm c).val=c.val :=
  congrArg Subtype.val ((cleanStreamEquiv_fixedLength l).apply_symm_apply c)

/-- This is the actual ORIGINAL profile-fiber decoder, not an arbitrary
abstract reconstruction. Its copy profile keeps every unit shared at its
two real endpoint copies, including the OPEN multiplicity two. -/
theorem decodedEndpointRaw_numeric_card (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l}) :
    Nat.card (NumericSectorLabels (decodedEndpointRaw l c) S d m)=
      Nat.card (Numeric c.val.1.val S d m)*
        ∏i : Fin N,(Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m))^(c.val.2 i).length := by
  let Z := (cleanStreamEquiv_fixedLength l).symm c
  have hcard := cleanStream_numeric_card (d:=d) (m:=m) Z.val S
  rw [decode_cleanStream_eq l c] at hcard
  exact (Nat.card_congr (fixedLengthNumericEquiv l Z S)).trans hcard

/-- A surviving ORIGINAL summand really supplies the terminal's OWN gates
and OWN sector deficit, on the exact same canonical joint-profile code. -/
theorem decodedEndpointRaw_terminal_own_gates (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l})
    (hnum : Nonempty (NumericSectorLabels (decodedEndpointRaw l c) S d m))
    (hc : EverySchurEndpointGroupCrosses (decodedEndpointRaw l c))
    (hn : AllNoLeading (endpointSourceDegree j) l
      (multiWalkRawEquiv l (decodedEndpointRaw l c))) :
    Nonempty (Numeric c.val.1.val S d m) ∧ Cross c.val.1.val ∧
      AllNoLeading (endpointSourceDegree j) c.val.1.val.length c.val.1.val.raw ∧
      physicalNoSingletonRows c.val.1.val.length (nativeRaw c.val.1.val.length c.val.1.val.raw) ∧
      Deficit c.val.1.val S=endpointSectorTraceDeficit (decodedEndpointRaw l c) S := by
  let Z := (cleanStreamEquiv_fixedLength l).symm c
  have hnumZ : Nonempty (Numeric Z.val S d m) :=
    hnum.map (fixedLengthNumericEquiv l Z S)
  have hcZ : Cross Z.val := (fixedLengthCross_iff l Z).mp hc
  have hraw : multiWalkRawEquiv l (decodedEndpointRaw l c)=fixedLengthRaw l Z :=
    (multiWalkRawEquiv l).apply_symm_apply _
  have hnZ : AllNoLeading (endpointSourceDegree j) Z.val.length Z.val.raw := by
    rw [hraw] at hn
    exact (fixedLengthLeading_iff l Z).mp hn
  have ht := cleanStream_terminal_own_gates Z.val S hnumZ hcZ hnZ
  rw [decode_cleanStream_eq l c] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,
    ht.2.2.2.2.trans (fixedLengthDeficit l Z S).symm⟩
end OriginalJointProfile
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean

end

/-! ## `clean_stream_signed_mass` -/

section

/-! Exact ORIGINAL signed sector mass, including
its unchanged inactive-projector sign, is factored along the SAME actual
clean-strip relation. No multiplicative-weight field is assumed. The
local mass law is proved from the actual native palette inverse and the
two-incidence length law, then extended by Relation.weight. The final
fixed-profile finite sum leaves the unique ALL-label normalization
2^N*N! entirely to the separate actual terminal-count argument. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {j N d m : ℕ}

/-- Original signed projector sector on the actual native raw word. -/
noncomputable def stateSignedSectorKernel (X : State j N)
    (S : Finset (Fin j)) (d m : ℕ) : ℝ :=
  signedEndpointSectorKernel (nativeRaw X.length X.raw) S d m

noncomputable def endpointResidualSectorKernel {l : Fin j → ℕ}
    (P : SchurEndpointRawPairing l) (S : Finset (Fin j)) (d m : ℕ) : ℝ :=
  if EverySchurEndpointGroupCrosses P ∧
      AllNoLeading (endpointSourceDegree j) l (multiWalkRawEquiv l P)
  then signedEndpointSectorKernel P S d m else 0

noncomputable def stateResidualSectorKernel (X : State j N)
    (S : Finset (Fin j)) (d m : ℕ) : ℝ :=
  if Cross X ∧ AllNoLeading (endpointSourceDegree j) X.length X.raw
  then stateSignedSectorKernel X S d m else 0

private theorem fresh_card : Nat.card (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m)=m*d.descFactorial 2 := by
  change Nat.card (Fin m × (Fin 2 ↪ Fin d))=m*d.descFactorial 2
  rw [Nat.card_prod,Nat.card_fin]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

/-- Both actual incidences contribute one edge, even in the OPEN branch.
This is not a copywise independent profile assumption. -/
private theorem unitEquiv_total_length (X : State j N) (i : Fin N)
    (π : Equiv.Perm (Fin 2)) :
    (∑b : Fin j,((unitEquiv i) (π,X)).val.length b)=(∑b : Fin j,X.length b)+2 := by
  let src : Unit→ Fin j:=fun _=>X.source i
  let tgt : Unit→ Fin j:=fun _=>X.target i
  have hpoint (b : Fin j) : ((unitEquiv i) (π,X)).val.length b=
      FiniteUniformAverage.incidentMode src tgt X.length b (fun _=>1) := by
    rw [unitEquiv_length]
    calc
      _=X.length b+∑e : Unit,
          FiniteUniformAverage.incidentMultiplicity src tgt b e*(1 : ℕ) := by
        by_cases hs : X.source i=b <;> by_cases ht : X.target i=b <;>
          simp [src,tgt,FiniteUniformAverage.incidentMultiplicity,hs,ht,Nat.add_assoc]
      _=_ := (FiniteUniformAverage.incidentMode_eq_full_sum
        src tgt X.length b (fun _ : Unit=>1)).symm
  calc
    _=∑b : Fin j,FiniteUniformAverage.incidentMode src tgt X.length b (fun _=>1) :=
      Finset.sum_congr rfl (fun b _=>hpoint b)
    _=(∑b : Fin j,X.length b)+2*(∑e : Unit,(1 : ℕ)) :=
      FiniteUniformAverage.sum_incident_modes src tgt X.length (fun _=>1)
    _=_:=by simp

/-- Exact all-palette mass law for every TRUE local writer. Zero palettes
and zero d are handled by the same inverse/card identity, without division
cancellation. S and therefore (−1/d)^(j−|S|) are literally unchanged. -/
theorem unitEquiv_signedSectorKernel (X : State j N) (S : Finset (Fin j))
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    stateSignedSectorKernel ((unitEquiv i) (π,X)).val S d m=
      stateSignedSectorKernel X S d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m := by
  have hcard :
      (Nat.card (Numeric ((unitEquiv i) (π,X)).val S d m) : ℝ)=
        (Nat.card (Numeric X S d m) : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ) := by
    rw [unitEquiv_numeric_card,fresh_card,Nat.cast_mul,Nat.cast_mul]
    ring
  have hpow : 2*((∑b : Fin j,((unitEquiv i) (π,X)).val.length b)+j)=
      2*((∑b : Fin j,X.length b)+j)+4 := by
    rw [unitEquiv_total_length]
    omega
  unfold stateSignedSectorKernel signedEndpointSectorKernel SchurSourcePhysical.SourceClean.orientedUnitMass
  change (-(d : ℝ)⁻¹)^(j-S.card)*
      (Nat.card (Numeric ((unitEquiv i) (π,X)).val S d m) : ℝ)*
      (d : ℝ)⁻¹^(2*((∑b : Fin j,((unitEquiv i) (π,X)).val.length b)+j))=_
  rw [hcard,hpow,pow_add]
  ring

/-- Centering and all-NoLeading are moved only after the ACTUAL numerical
fiber is known nonempty. Empty fibers are zero in the complete signed
mass, so they need no fictitious numerical/properness certificate. -/
theorem unitEquiv_residualSectorKernel (X : State j N) (S : Finset (Fin j))
    (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    stateResidualSectorKernel ((unitEquiv i) (π,X)).val S d m=
      stateResidualSectorKernel X S d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m := by
  let Y := ((unitEquiv i) (π,X)).val
  have hmass := unitEquiv_signedSectorKernel (d:=d) (m:=m) X S i π
  change stateSignedSectorKernel Y S d m=
    stateSignedSectorKernel X S d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m at hmass
  change (if Cross Y ∧AllNoLeading (endpointSourceDegree j) Y.length Y.raw then
      stateSignedSectorKernel Y S d m else 0)=
    (if Cross X ∧AllNoLeading (endpointSourceDegree j) X.length X.raw then
      stateSignedSectorKernel X S d m else 0)*SchurSourcePhysical.SourceClean.orientedUnitMass d m
  by_cases hn : Nonempty (Numeric Y S d m)
  · obtain ⟨lab⟩ := hn
    have hgate : (Cross Y ∧AllNoLeading (endpointSourceDegree j) Y.length Y.raw) ↔
        (Cross X ∧AllNoLeading (endpointSourceDegree j) X.length X.raw) :=
      and_congr (unitEquiv_cross_iff X i π)
        (unitEquiv_allNoLeading_iff_of_numeric X S i π lab)
    by_cases hg : Cross X ∧AllNoLeading (endpointSourceDegree j) X.length X.raw
    · have hy := hgate.mpr hg
      rw [ite_eq_left hy,ite_eq_left hg]
      exact hmass
    · have hy : ¬(Cross Y ∧AllNoLeading (endpointSourceDegree j) Y.length Y.raw) :=
        fun h => hg (hgate.mp h)
      rw [ite_eq_right hy,ite_eq_right hg,zero_mul]
  · let : IsEmpty (Numeric Y S d m) := ⟨fun lab => hn ⟨lab⟩⟩
    have hy0 : stateSignedSectorKernel Y S d m=0 := by
      unfold stateSignedSectorKernel signedEndpointSectorKernel
      change (-(d : ℝ)⁻¹)^(j-S.card)*(Nat.card (Numeric Y S d m) : ℝ)*
        (d : ℝ)⁻¹^(2*((∑b : Fin j,Y.length b)+j))=0
      rw [Nat.card_of_isEmpty]
      simp only [Nat.cast_zero,mul_zero,zero_mul]
    have hx0 : stateSignedSectorKernel X S d m*SchurSourcePhysical.SourceClean.orientedUnitMass d m=0 :=
      hmass.symm.trans hy0
    by_cases hg : Cross X ∧AllNoLeading (endpointSourceDegree j) X.length X.raw
    · rw [ite_eq_left hg]
      by_cases hy : Cross Y ∧AllNoLeading (endpointSourceDegree j) Y.length Y.raw
      · rw [ite_eq_left hy,hy0,hx0]
      · rw [ite_eq_right hy,hx0]
    · rw [ite_eq_right hg,zero_mul]
      by_cases hy : Cross Y ∧AllNoLeading (endpointSourceDegree j) Y.length Y.raw
      · rw [ite_eq_left hy,hy0]
      · rw [ite_eq_right hy]

section SameRelation
/-- A theorem about the SAME actual relation; its multiplicativity is
proved above from native labels and original dimension normalization. -/
theorem relation_signedSectorKernel (S : Finset (Fin j)) {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X) :
    stateSignedSectorKernel X S d m=
      (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(L i).length)*stateSignedSectorKernel T S d m := by
  have hm := h.weight (fun Z => stateSignedSectorKernel Z S d m)
    (fun _ _ => SchurSourcePhysical.SourceClean.orientedUnitMass d m)
    (fun i π a => unitEquiv_signedSectorKernel a.val S i π) (fun _ _ _ _ => rfl)
  rw [Finset.prod_pow_eq_pow_sum] at hm
  exact hm.trans (mul_comm _ _)

theorem relation_residualSectorKernel (S : Finset (Fin j)) {T X : State j N}
    {L : Fin N → List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).Relation T L X) :
    stateResidualSectorKernel X S d m=
      (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(L i).length)*stateResidualSectorKernel T S d m := by
  have hm := h.weight (fun Z => stateResidualSectorKernel Z S d m)
    (fun _ _ => SchurSourcePhysical.SourceClean.orientedUnitMass d m)
    (fun i π a => unitEquiv_residualSectorKernel a.val S i π) (fun _ _ _ _ => rfl)
  rw [Finset.prod_pow_eq_pow_sum] at hm
  exact hm.trans (mul_comm _ _)

theorem cleanStream_residualSectorKernel (X : State j N) (S : Finset (Fin j)) :
    stateResidualSectorKernel X S d m=
      (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length)*
        stateResidualSectorKernel (cleanStreamEquiv X).1.val S d m :=
  relation_residualSectorKernel S
    ((cleanStripSystem (r:=endpointSourceDegree j)
      (α:=endpointSourceAttachment j) (N:=N)).encodeEquiv_relation X)
end SameRelation

section OriginalFiniteFamily
noncomputable local instance round70CircleEndpointProfileFintype (l : Fin j → ℕ) :
    Fintype {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l} := Fintype.ofFinite _

private theorem fixedLength_residualSectorKernel (l : Fin j → ℕ)
    (Z : {X : State j N // X.length=l}) (S : Finset (Fin j)) :
    endpointResidualSectorKernel (nativeRaw l (fixedLengthRaw l Z)) S d m=
      stateResidualSectorKernel Z.val S d m := by
  obtain ⟨⟨P,E,hrows⟩,rfl⟩ := (fixedLengthDataEquiv l).symm.surjective Z
  simp only [fixedLengthRaw,Equiv.apply_symm_apply]
  change endpointResidualSectorKernel (nativeRaw l P) S d m=
    stateResidualSectorKernel ⟨l,P,E,hrows⟩ S d m
  unfold endpointResidualSectorKernel stateResidualSectorKernel Cross
    stateSignedSectorKernel nativeRaw
  simp only [Equiv.apply_symm_apply]

/-- Exact ORIGINAL fixed-profile signed sector family. The same terminal,
same ALL-labeled stream and both endpoint incidences are retained. No
2^N*N! factor is introduced or removed by this mass identity. -/
theorem decodedEndpointRaw_residualSectorKernel (l : Fin j → ℕ) (S : Finset (Fin j))
    (c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l}) :
    endpointResidualSectorKernel (decodedEndpointRaw l c) S d m=
      (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
        stateResidualSectorKernel c.val.1.val S d m := by
  let Z := (cleanStreamEquiv_fixedLength l).symm c
  have hm := cleanStream_residualSectorKernel (d:=d) (m:=m) Z.val S
  have he : cleanStreamEquiv Z.val=c.val :=
    congrArg Subtype.val ((cleanStreamEquiv_fixedLength l).apply_symm_apply c)
  rw [he] at hm
  exact (fixedLength_residualSectorKernel l Z S).trans hm

theorem sum_fixedProfile_residualSectorKernel (l : Fin j → ℕ) (S : Finset (Fin j)) :
    (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l}, endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)=
      ∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
        cleanStreamProfile c=l},
        (SchurSourcePhysical.SourceClean.orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
          stateResidualSectorKernel c.val.1.val S d m := by
  apply Finset.sum_congr rfl
  intro c _
  exact decodedEndpointRaw_residualSectorKernel l S c

/-- Calibrated finite family, retaining the genuine oriented factor
(a*gamma/2) and all actual stream letters before any absolute value. -/
theorem sum_fixedProfile_residualSectorKernel_calibrated
    (l : Fin j → ℕ) (S : Finset (Fin j)) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
      cleanStreamProfile c=l}, endpointResidualSectorKernel (decodedEndpointRaw l c) S d m)=
      ∑c : {c : CleanStreamCode (endpointSourceDegree j) (endpointSourceAttachment j) N //
        cleanStreamProfile c=l},
        (gramFiniteFeatureScale d*γ/2)^(∑i : Fin N,(c.val.2 i).length)*
          stateResidualSectorKernel c.val.1.val S d m := by
  rw [sum_fixedProfile_residualSectorKernel,
    EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath.CleanNumeric.orientedUnitMass_eq_featureScale d m hd hcal]
end OriginalFiniteFamily
end EllipsoidFitting.Graph.CompressedLiftGram.SchurEndpointPhysical.EndpointClean

end
