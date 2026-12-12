import graph.offdiag.schur.source.compressed_record_finite_count
import graph.offdiag.schur.source.clean_numeric_state
import graph.offdiag.schur.source.dirty_gram_run_bound
import graph.multi.walk.clean.open_writer_boundary
import graph.multi.walk.clean.full_signed_family
import graph.multi.walk.clean.terminal_size_bound
import graph.finite.exceptional_count
import graph.offdiag.schur.component.dimension_mass

/-!
# Terminal

This module collects the following parts, each in its own section:

- `terminal_normalized_count`
- `terminal_signed_mass`
-/

/-! ## `terminal_normalized_count` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource BoundedProfile
open MultiWalkSource.RawCleanUnitState
variable {I : Type} [Fintype I] {d m N : ℕ}

noncomputable local instance sourceTerminalProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile I B) := Fintype.ofFinite _

noncomputable def terminalLengthHorizon (τ : I  →  FramedShape) (u : ℕ) : ℕ :=
  8*(∑b : I,(τ b).squares)+9*Fintype.card I+212*u
noncomputable def terminalRunHorizon (τ : I  →  FramedShape) (u : ℕ) : ℕ :=
  2*(∑b : I,(τ b).squares)+3*Fintype.card I+53*u
noncomputable def terminalRowHorizon (τ : I  →  FramedShape) (u : ℕ) : ℕ :=
  (∑b : I,(τ b).squares)+terminalLengthHorizon τ u+Fintype.card I

/-- This is the actual zero-unit State domain. Its OWN original raw has
proper numerical labels, BOTH selectors, the actual centering survivor,
and the specified OWN surplus. No predicate is replaced by a size bound. -/
noncomputable def TerminalPredicate (τ : I  →  FramedShape) (q u d m : ℕ)
    (X : SourceClean.State τ (fun _=>0) N) : Prop :=
  (∀i,X.units i=0) ∧
    Nonempty (SourceClean.Numeric τ (fun _=>0) X d m) ∧
      SourceClean.Reduced τ (fun _=>0) X ∧
        ¬HasSingleRootConstraintComponent τ X.length (fun _=>0)
          (SourceClean.actualRaw τ (fun _=>0) X) ∧
        recordSurplus τ X.length (SourceClean.actualRaw τ (fun _=>0) X) q=u

abbrev TerminalLayer (τ : I  →  FramedShape) (q u N d m : ℕ) :=
  {X : SourceClean.State τ (fun _=>0) N //TerminalPredicate τ q u d m X}
abbrev FixedTerminalLayer (τ : I  →  FramedShape) (l : I  →  ℕ) (q u N d m : ℕ) :=
  {T : TerminalLayer τ q u N d m //T.val.length=l}

private noncomputable def terminalOccupiedRaw (τ : I  →  FramedShape) (q u N d m : ℕ)
    (T : TerminalLayer τ q u N d m) : OccupiedActualReducedRaw τ T.val.length d m :=
  ⟨SourceClean.actualRaw τ (fun _=>0) T.val,
    T.property.2.1,T.property.2.2.1.1,T.property.2.2.1.2⟩

/-- OWN horizon, proved only for actual zero-unit terminal members. It
is NOT asserted for all raw members in the larger fixed-profile count. -/
theorem terminalLayer_length_le (τ : I  →  FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u N d m : ℕ) (hcopies : Fintype.card I=2*q) (T : TerminalLayer τ q u N d m) :
    (∑b : I,T.val.length b)  ≤  terminalLengthHorizon τ u := by
  obtain ⟨Y⟩ := T.property.2.1
  let X := T.val
  let P := terminalOccupiedRaw τ q u N d m T
  let Z := Y.toNumeric
  have hb := no_units_total_le_dirty_row_charge X T.property.1
  rw [MultiWalkChart.rowSetoid_eq] at hb
  have hD := OriginalSourceDirty.dirtyEdges_card_le_original_squares_slack
    τ X.length X.raw Y hshape T.property.2.2.1.1
  have hcont := Stationary.GeneratedLabels.common_tracefree_reduced_continuation_le
    τ X.length P.val Y hshape T.property.2.2.1.1 T.property.2.2.1.2
      q hcopies T.property.2.2.2.1
  have ht := schurSource_surviving_component_gap_add_pair_slack
    τ X.length Z.sourceRows Z.sourceCircles Z.walkRows Z.gramCircles Z.rootCircle
      Z.pairing hshape Z.gram_distinct q hcopies T.property.2.2.2.1
  change (q : ℤ)+1+(sourceAngularPairSlack τ X.length hshape P.val : ℤ)  ≤ 
    generatedComponentDeficit τ X.length (fun _=>0) P.val at ht
  have hu := recordSurplus_spec τ X.length hshape P q hcopies T.property.2.2.2.1
  have hPu : recordSurplus τ X.length P.val q=u := T.property.2.2.2.2
  rw [hPu] at hu
  have hr : 0  ≤  (quotientContinuationCost (rowSetoid τ X.length (fun _=>0) P.val) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have hbi : (((∑b : I,X.length b) : ℕ) : ℤ)  ≤ 
      2*(Nat.card (DirtyEdge (MultiWalkChart.sourceDegree τ (fun _=>0)) X.length X.raw) : ℤ)+
        (Fintype.card I : ℤ)+3*(quotientContinuationCost
          (rowSetoid τ X.length (fun _=>0) P.val) : ℤ) := by exact_mod_cast hb
  have hg : (((∑b : I,X.length b) : ℕ) : ℤ)  ≤ 
      8*((∑b : I,(τ b).squares) : ℤ)+9*(Fintype.card I : ℤ)+212*(u : ℤ) := by
    dsimp only [X,P,terminalOccupiedRaw,OriginalSourceDirty.actualRaw,SourceClean.actualRaw] at *
    omega
  change (∑b : I,X.length b)  ≤  8*(∑b : I,(τ b).squares)+9*Fintype.card I+212*u
  exact_mod_cast hg

theorem terminalLayer_runs_le (τ : I  →  FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u N d m : ℕ) (hcopies : Fintype.card I=2*q) (T : TerminalLayer τ q u N d m) :
    N  ≤  terminalRunHorizon τ u := by
  obtain ⟨Y⟩ := T.property.2.1
  have h := OriginalSourceDirty.cleanRunLabels_le_two_original_squares
    τ T.val.length T.val.raw Y hshape T.property.2.2.1.1 T.property.2.2.1.2
      q hcopies T.property.2.2.2.1 T.val.labels
  change N  ≤  2*(∑b : I,(τ b).squares)+3*Fintype.card I+
    53*recordSurplus τ T.val.length (SourceClean.actualRaw τ (fun _=>0) T.val) q at h
  simpa only [T.property.2.2.2.2,terminalRunHorizon] using h

abbrev CenteredNativeRaw (τ : I  →  FramedShape) (l : I  →  ℕ) (q u d m : ℕ) :=
  {Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _=>0)) l //
    OccupiedActualReduced τ l d m (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l Q) ∧
      ¬HasSingleRootConstraintComponent τ l (fun _=>0)
        (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l Q) ∧
      recordSurplus τ l (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l Q) q=u}

noncomputable def centeredNativeActualEquiv (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u d m : ℕ) : CenteredNativeRaw τ l q u d m ≃ CenteredReducedRaw τ l q u d m where
  toFun Q := ⟨⟨MultiWalkChart.rawPairingEquiv τ (fun _=>0) l Q.val,Q.property.1⟩,Q.property.2⟩
  invFun P := ⟨(MultiWalkChart.rawPairingEquiv τ (fun _=>0) l).symm P.val.val,by
    simpa only [Equiv.apply_symm_apply] using And.intro P.val.property P.property⟩
  left_inv Q := Subtype.ext ((MultiWalkChart.rawPairingEquiv τ (fun _=>0) l).symm_apply_apply Q.val)
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l).apply_symm_apply P.val.val

noncomputable local instance terminalNativeLayerFintype (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u d m : ℕ) : Fintype (CenteredNativeRaw τ l q u d m) := Fintype.ofFinite _
noncomputable local instance terminalNativeLabelsFintype (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u d m N : ℕ) (Q : CenteredNativeRaw τ l q u d m) :
    Fintype (CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0))
      (MultiWalkChart.sourceAttachment τ) l Q.val N) := Fintype.ofFinite _

private theorem nativeLayer_rows (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (Q : CenteredNativeRaw τ l q u d m) :
    NoSingletonRows (MultiWalkChart.sourceDegree τ (fun _=>0))
      (MultiWalkChart.sourceAttachment τ) l Q.val := by
  obtain ⟨Y⟩ := Q.property.1.1
  have h := (Stationary.GeneratedLabels.common_reduced_domain τ l (fun _=>0)
    (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l Q.val) Y hshape
      Q.property.1.2.1 Q.property.1.2.2).1
  unfold NoSingletonRows NoSingletonPhysicalRows at *
  rw [MultiWalkChart.rowSetoid_eq]
  exact h

private noncomputable def fixedTerminalRaw (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (T : FixedTerminalLayer τ l q u N d m) : CenteredNativeRaw τ l q u d m := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    exact ⟨Q,⟨hX.2.1,hX.2.2.1.1,hX.2.2.1.2⟩,hX.2.2.2.1,hX.2.2.2.2⟩

private noncomputable def fixedTerminalLabels (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
    CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0)) (MultiWalkChart.sourceAttachment τ)
      l (fixedTerminalRaw τ l q u N d m T).val N := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    exact E

private noncomputable def fixedTerminalCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (q u N d m : ℕ) (T : FixedTerminalLayer τ l q u N d m) :
    ΣQ : CenteredNativeRaw τ l q u d m,
      CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0))
        (MultiWalkChart.sourceAttachment τ) l Q.val N :=
  ⟨fixedTerminalRaw τ l q u N d m T,fixedTerminalLabels τ l q u N d m T⟩

private noncomputable def stateOfNativeCode (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (C : ΣQ : CenteredNativeRaw τ l q u d m,
      CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0))
        (MultiWalkChart.sourceAttachment τ) l Q.val N) : SourceClean.State τ (fun _=>0) N :=
  ⟨l,C.1.val,C.2,nativeLayer_rows τ l hshape q u d m C.1⟩

private theorem fixedTerminalCode_rebuild (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (T : FixedTerminalLayer τ l q u N d m) :
    stateOfNativeCode τ l hshape q u N d m (fixedTerminalCode τ l q u N d m T)=T.val.val := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

private theorem fixedTerminalCode_injective (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Function.Injective (fixedTerminalCode τ l q u N d m) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  exact (fixedTerminalCode_rebuild τ l hshape q u N d m T).symm.trans
    ((congrArg (stateOfNativeCode τ l hshape q u N d m) h).trans
      (fixedTerminalCode_rebuild τ l hshape q u N d m U))

theorem fixedTerminalLayer_finite (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Finite (FixedTerminalLayer τ l q u N d m) :=
  Finite.of_injective (fixedTerminalCode τ l q u N d m)
    (fixedTerminalCode_injective τ l hshape q u N d m)

noncomputable def runLabelNormalizer (N : ℕ) : ℝ := ((2^N*N.factorial : ℕ) : ℝ)
theorem runLabelNormalizer_pos (N : ℕ) : 0 < runLabelNormalizer N := by
  unfold runLabelNormalizer
  exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) N) (Nat.factorial_pos N)

noncomputable def normalizedRunLabelCard (τ : I  →  FramedShape) (l : I  →  ℕ)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _=>0)) l) (N : ℕ) : ℝ :=
  (Nat.card (CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0))
    (MultiWalkChart.sourceAttachment τ) l Q N) : ℝ)/runLabelNormalizer N

theorem normalizedRunLabelCard_eq_indicator (τ : I  →  FramedShape) (l : I  →  ℕ)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _=>0)) l) (N : ℕ) :
    normalizedRunLabelCard τ l Q N=
      if N=cleanRunCount (MultiWalkChart.sourceDegree τ (fun _=>0))
        (MultiWalkChart.sourceAttachment τ) l Q then 1 else 0 := by
  unfold normalizedRunLabelCard
  rw [cleanRunLabels_card_at]
  split_ifs
  · exact div_self (ne_of_gt (runLabelNormalizer_pos N))
  · simp only [Nat.cast_zero,zero_div]

/-- The unique run index is summed, not bounded independently. Hence
there is NO extra factor counting possible N values after normalization. -/
theorem sum_normalizedRunLabelCard_le_one (τ : I  →  FramedShape) (l : I  →  ℕ)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _=>0)) l) (M : ℕ) :
    (∑N∈Finset.range (M+1),normalizedRunLabelCard τ l Q N)  ≤  1 := by
  simp_rw [normalizedRunLabelCard_eq_indicator]
  let k := cleanRunCount (MultiWalkChart.sourceDegree τ (fun _=>0))
    (MultiWalkChart.sourceAttachment τ) l Q
  change (∑N∈Finset.range (M+1),if N=k then (1 : ℝ) else 0)  ≤  1
  by_cases hk : k∈Finset.range (M+1)
  · have hs : (∑N∈Finset.range (M+1),if N=k then (1 : ℝ) else 0)=
        (if k=k then 1 else 0) := by
      apply Finset.sum_eq_single k
      · intro n hn hnk
        exact ite_eq_right hnk
      · intro hnot
        exact False.elim (hnot hk)
    simpa only [ite_true] using hs.le
  · have hs : (∑N∈Finset.range (M+1),if N=k then (1 : ℝ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hnk : n ≠ k := fun h=>hk (h ▸ hn)
      exact ite_eq_right hnk
    rw [hs]
    norm_num

private theorem fixedTerminalLayer_card_le_labels (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Nat.card (FixedTerminalLayer τ l q u N d m)  ≤ 
      ∑Q : CenteredNativeRaw τ l q u d m,
        Nat.card (CleanRunLabels (MultiWalkChart.sourceDegree τ (fun _=>0))
          (MultiWalkChart.sourceAttachment τ) l Q.val N) := by
  have h := Nat.card_le_card_of_injective (fixedTerminalCode τ l q u N d m)
    (fixedTerminalCode_injective τ l hshape q u N d m)
  simpa only [Nat.card_sigma] using h

/-- ALL run labels, and their unique index, are normalized exactly once
on the same fixed-profile terminal subtype. -/
theorem fixedTerminalLayer_normalized_sum_le_raw (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m M : ℕ) :
    (∑N∈Finset.range (M+1),
      (Nat.card (FixedTerminalLayer τ l q u N d m) : ℝ)/runLabelNormalizer N)  ≤ 
        (Nat.card (CenteredReducedRaw τ l q u d m) : ℝ) := by
  have hN (N : ℕ) :
      (Nat.card (FixedTerminalLayer τ l q u N d m) : ℝ)/runLabelNormalizer N  ≤ 
        ∑Q : CenteredNativeRaw τ l q u d m,normalizedRunLabelCard τ l Q.val N := by
    simp only [normalizedRunLabelCard]
    rw [←Finset.sum_div]
    apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
    exact_mod_cast fixedTerminalLayer_card_le_labels τ l hshape q u N d m
  calc
    _ ≤ ∑N∈Finset.range (M+1),∑Q : CenteredNativeRaw τ l q u d m,
        normalizedRunLabelCard τ l Q.val N := Finset.sum_le_sum (fun N _=>hN N)
    _=∑Q : CenteredNativeRaw τ l q u d m,
        ∑N∈Finset.range (M+1),normalizedRunLabelCard τ l Q.val N := Finset.sum_comm
    _ ≤ ∑_Q : CenteredNativeRaw τ l q u d m,(1 : ℝ) :=
      Finset.sum_le_sum (fun Q _=>sum_normalizedRunLabelCard_le_one τ l Q.val M)
    _=(Nat.card (CenteredNativeRaw τ l q u d m) : ℝ) := by simp [Nat.card_eq_fintype_card]
    _=(Nat.card (CenteredReducedRaw τ l q u d m) : ℝ) := by
      rw [Nat.card_congr (centeredNativeActualEquiv τ l q u d m)]

noncomputable def terminalLengthEquiv (τ : I  →  FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    TerminalLayer τ q u N d m ≃
      Σl : BoundedNatProfile I (terminalLengthHorizon τ u),FixedTerminalLayer τ l.val q u N d m where
  toFun T := ⟨⟨T.val.length,terminalLayer_length_le τ hshape q u N d m hcopies T⟩,⟨T,rfl⟩⟩
  invFun Z := Z.2.val
  left_inv _ := rfl
  right_inv Z := by rcases Z with ⟨⟨l,hl⟩,T,hT⟩;cases hT;rfl

theorem terminalLayer_finite (τ : I  →  FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (hcopies : Fintype.card I=2*q) : Finite (TerminalLayer τ q u N d m) := by
  let : ∀l : BoundedNatProfile I (terminalLengthHorizon τ u),
      Finite (FixedTerminalLayer τ l.val q u N d m) :=
    fun l=>fixedTerminalLayer_finite τ l.val hshape q u N d m
  exact Finite.of_injective (terminalLengthEquiv τ hshape q u N d m hcopies)
    (terminalLengthEquiv τ hshape q u N d m hcopies).injective

/-- Actual complete finite terminal count. The completion factor remains
at its ACTUAL length profile; physical/aspect cancellation can be applied
before summing those profiles. No Rmax completion replacement occurs. -/
theorem terminalLayer_normalized_sum_le_profile_records
    (τ : I  →  FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u d m M : ℕ) (hcopies : Fintype.card I=2*q) :
    (∑N∈Finset.range (M+1),(Nat.card (TerminalLayer τ q u N d m) : ℝ)/runLabelNormalizer N)  ≤ 
      ∑l : BoundedNatProfile I (terminalLengthHorizon τ u),
        (compressedRecordPool τ l.val (386*u) : ℝ)*
          (2 : ℝ)^(Nat.card (Row τ l.val)/2) := by
  let : ∀(N : ℕ) (l : BoundedNatProfile I (terminalLengthHorizon τ u)),
      Finite (FixedTerminalLayer τ l.val q u N d m) :=
    fun N l=>fixedTerminalLayer_finite τ l.val hshape q u N d m
  have hcard (N : ℕ) : (Nat.card (TerminalLayer τ q u N d m) : ℝ)=
      ∑l : BoundedNatProfile I (terminalLengthHorizon τ u),
        (Nat.card (FixedTerminalLayer τ l.val q u N d m) : ℝ) := by
    exact_mod_cast (show Nat.card (TerminalLayer τ q u N d m)=
      ∑l : BoundedNatProfile I (terminalLengthHorizon τ u),
        Nat.card (FixedTerminalLayer τ l.val q u N d m) by
      rw [Nat.card_congr (terminalLengthEquiv τ hshape q u N d m hcopies),Nat.card_sigma])
  simp_rw [hcard,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  apply (fixedTerminalLayer_normalized_sum_le_raw τ l.val hshape q u d m M).trans
  exact_mod_cast centeredReducedRaw_card_le τ l.val hshape q u d m hcopies

noncomputable def terminalAddressPool (τ : I  →  FramedShape) (u : ℕ) : ℕ :=
  (terminalRowHorizon τ u+1)^(386*u)*(4*terminalRowHorizon τ u+1)^(1544*u)*
    (1+(4*(∑b : I,(τ b).squares)+2*Nat.card I)*256)^(Nat.card I)

theorem compressedRecordPool_le_terminalAddressPool (τ : I  →  FramedShape) (l : I  →  ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (u : ℕ)
    (hl : (∑b : I,l b)  ≤  terminalLengthHorizon τ u) :
    compressedRecordPool τ l (386*u)  ≤  terminalAddressPool τ u := by
  have hR : Nat.card (Row τ l)  ≤  terminalRowHorizon τ u := by
    rw [schurPhysicalRow_card]
    unfold terminalRowHorizon
    omega
  have hK : Nat.card (OriginalSlot τ l)  ≤  4*terminalRowHorizon τ u := by
    rw [schurOriginalSlots_card τ l hshape]
    exact Nat.mul_le_mul_left 4 hR
  unfold compressedRecordPool terminalAddressPool
  have he : 4*(386*u)=1544*u := by omega
  rw [he]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.add_le_add_right hR 1) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right hK 1) _))

/-- Address pools may use the OWN terminal horizon. The completion factor
is still INSIDE the profile sum at its actual physical row count. -/
theorem terminalLayer_normalized_sum_le_address_pool
    (τ : I  →  FramedShape) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u d m M : ℕ) (hcopies : Fintype.card I=2*q) :
    (∑N∈Finset.range (M+1),(Nat.card (TerminalLayer τ q u N d m) : ℝ)/runLabelNormalizer N)  ≤ 
      (terminalAddressPool τ u : ℝ)*
        ∑l : BoundedNatProfile I (terminalLengthHorizon τ u),
          (2 : ℝ)^(Nat.card (Row τ l.val)/2) := by
  apply (terminalLayer_normalized_sum_le_profile_records τ hshape q u d m M hcopies).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast compressedRecordPool_le_terminalAddressPool τ l.val hshape u l.property)
    (by positivity)

/-- The finite profile pool costs only j addresses, not H addresses.
This cardinal lemma does not discard the actual completion weights in
the preceding profile sum and is not an analytic funding assertion. -/
theorem terminalLengthProfiles_card_le (τ : I  →  FramedShape) (u : ℕ) :
    Nat.card (BoundedNatProfile I (terminalLengthHorizon τ u))  ≤ 
      (Fintype.card I+terminalLengthHorizon τ u)^(Fintype.card I) := by
  apply (boundedNatProfile_card_le_choose I (terminalLengthHorizon τ u)).trans
  have hs : Fintype.card I+terminalLengthHorizon τ u-terminalLengthHorizon τ u=Fintype.card I := by omega
  rw [←Nat.choose_symm (by omega : terminalLengthHorizon τ u  ≤ 
    Fintype.card I+terminalLengthHorizon τ u),hs]
  exact Nat.choose_le_pow _ _

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceRecord

end

/-! ## `terminal_signed_mass` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport GramRankOne
variable {I : Type} [Fintype I] {d m N : ℕ}

noncomputable local instance sourcePaletteQuotientFintype {V : Type*} [Finite V]
    (r : Setoid V) : Fintype (Quotient r) := Fintype.ofFinite _

/-- The actual signed projector mass is the same-original-label sum,
with the exact actual physical Gaussian normalizer unchanged. -/
theorem actualSignedRootMass_traceFree_eq_sameRaw (τ : I  →  FramedShape) (l : I  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) (a : Fin d) :
    Stationary.actualSignedRootMass (m:=m) τ l (fun _=>0) P (fun _=>some a)=
      (∑Y : SameRawLabels τ l (fun _=>0) P d m,
        ∏b : I,traceFreeDiagonalWeight a (Y.rootCircle b))*
          (d : ℝ)⁻¹^(2*Nat.card (Row τ l)) := by
  unfold Stationary.actualSignedRootMass
  apply congrArg (fun x : ℝ => x*(d : ℝ)⁻¹^(2*Nat.card (Row τ l)))
  have h := (sameRawGeneratedLabelsEquiv (τ:=τ) (l:=l) (s:=fun _=>0)
    (P:=P) (d:=d) (m:=m)).sum_comp (fun Y =>
      ∏b : I,schurSourceProjectedRootWeight (some a) 0
        (Y.circle (Quotient.mk _ (.inr (.inr b)))))
  apply h.symm.trans
  apply Finset.sum_congr rfl
  intro Y _
  simp only [schurSourceProjectedRootWeight,ite_true]
  rfl

theorem actualSignedRootMass_traceFree_component_bound
    (τ : I  →  FramedShape) (l : I  →  ℕ) (P : RawPairing τ l (fun _=>0))
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : ¬HasSingleRootConstraintComponent τ l (fun _=>0) P) (a : Fin d) :
    |Stationary.actualSignedRootMass (m:=m) τ l (fun _=>0) P (fun _=>some a)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
        (d : ℝ)^(1-generatedComponentDeficit τ l (fun _=>0) P) := by
  rw [actualSignedRootMass_traceFree_eq_sameRaw,abs_mul,
    abs_of_nonneg (by positivity : 0  ≤  (d : ℝ)⁻¹^(2*Nat.card (Row τ l))),schurPhysicalRow_card]
  exact sameRaw_component_normalized_mass_le τ l (fun _=>0) P hd hcal hP a

/-- The actual singleton-root branch vanishes on the whole numerical
palette, including every coincidence between unrelated classes. -/
theorem actualSignedRootMass_traceFree_eq_zero_of_singleRoot
    (hd : d  ≠  0) (τ : I  →  FramedShape) (l : I  →  ℕ) (P : RawPairing τ l (fun _=>0))
    (hP : HasSingleRootConstraintComponent τ l (fun _=>0) P) (a : Fin d) :
    Stationary.actualSignedRootMass (m:=m) τ l (fun _=>0) P (fun _=>some a)=0 := by
  obtain ⟨K,b,hb⟩ := hP
  rw [actualSignedRootMass_traceFree_eq_sameRaw,
    sameRaw_root_label_sum_eq_zero_of_single_root_component hd τ l (fun _=>0) P K b hb a,zero_mul]

/-- Both selectors are evaluated on the SAME actual state as the signed
palette. A reduced actual state has precisely its actual raw root mass. -/
theorem SourceClean.signedMass_eq_actual_of_reduced (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (X : SourceClean.State τ s N) (hX : SourceClean.Reduced τ s X)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    SourceClean.signedMass (m:=m) τ s X kind=
      Stationary.actualSignedRootMass (m:=m) τ X.length s (SourceClean.actualRaw τ s X) kind := by
  unfold SourceClean.signedMass SourceClean.reducedLabelSum SourceClean.rootWeight
    Stationary.actualSignedRootMass
  simp only [ite_eq_left hX]

namespace SourceRecord

/-- The terminal's OWN integer deficit equals q+1+its computed surplus. -/
theorem terminalLayer_generatedDeficit_eq (τ : I  →  FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u : ℕ) (hcopies : Fintype.card I=2*q)
    (T : TerminalLayer τ q u N d m) :
    generatedComponentDeficit τ T.val.length (fun _=>0)
      (SourceClean.actualRaw τ (fun _=>0) T.val)=(q : ℤ)+1+(u : ℤ) := by
  let P : OccupiedActualReducedRaw τ T.val.length d m :=
    ⟨SourceClean.actualRaw τ (fun _=>0) T.val,T.property.2.1,
      T.property.2.2.1.1,T.property.2.2.1.2⟩
  have h := recordSurplus_spec τ T.val.length hshape P q hcopies T.property.2.2.2.1
  have hu : recordSurplus τ T.val.length P.val q=u := T.property.2.2.2.2
  rw [hu] at h
  change (u : ℤ)=generatedComponentDeficit τ T.val.length (fun _=>0)
    (SourceClean.actualRaw τ (fun _=>0) T.val)-(q : ℤ)-1 at h
  omega

/-- The SAME occupied centered terminal pays its row continuation by its
OWN surplus; no inherited terminal resource or source estimate is assumed. -/
theorem terminalLayer_rowContinuation_le (τ : I  →  FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u : ℕ) (hcopies : Fintype.card I=2*q)
    (T : TerminalLayer τ q u N d m) :
    quotientContinuationCost (rowSetoid τ T.val.length (fun _=>0)
      (SourceClean.actualRaw τ (fun _=>0) T.val))  ≤  11*u := by
  obtain ⟨Y⟩ := T.property.2.1
  have hc := Stationary.GeneratedLabels.common_tracefree_reduced_continuation_le
    τ T.val.length (SourceClean.actualRaw τ (fun _=>0) T.val) Y hshape
      T.property.2.2.1.1 T.property.2.2.1.2 q hcopies T.property.2.2.2.1
  have hd := terminalLayer_generatedDeficit_eq τ hshape q u hcopies T
  have hn : 0  ≤  (quotientContinuationCost (circleSetoid τ T.val.length (fun _=>0)
      (SourceClean.actualRaw τ (fun _=>0) T.val)) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have hb : (quotientContinuationCost (rowSetoid τ T.val.length (fun _=>0)
      (SourceClean.actualRaw τ (fun _=>0) T.val)) : ℤ)  ≤  11*(u : ℤ) := by omega
  exact_mod_cast hb

/-- The genuine signed terminal palette has its full q+u-dimensional
gain. Only the complete original-label root sum is absolute-valued. -/
theorem terminalLayer_traceFree_signedMass_le (τ : I  →  FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u : ℕ) (hcopies : Fintype.card I=2*q)
    (T : TerminalLayer τ q u N d m) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (a : Fin d) :
    |SourceClean.signedMass (m:=m) τ (fun _=>0) T.val (fun _=>some a)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.length (fun _=>0)
        (SourceClean.actualRaw τ (fun _=>0) T.val))))*(d : ℝ)^(-((q+u : ℕ) : ℤ)) := by
  rw [SourceClean.signedMass_eq_actual_of_reduced τ (fun _=>0) T.val T.property.2.2.1]
  have h := actualSignedRootMass_traceFree_component_bound τ T.val.length
    (SourceClean.actualRaw τ (fun _=>0) T.val) hd hcal T.property.2.2.2.1 a
  have hg := terminalLayer_generatedDeficit_eq τ hshape q u hcopies T
  have he : 1-generatedComponentDeficit τ T.val.length (fun _=>0)
      (SourceClean.actualRaw τ (fun _=>0) T.val)=-((q+u : ℕ) : ℤ) := by
    push_cast
    omega
  simpa only [he] using h

end SourceRecord
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
