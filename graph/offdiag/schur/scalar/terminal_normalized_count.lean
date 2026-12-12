import graph.offdiag.schur.scalar.clean_terminal_resources
import graph.offdiag.schur.scalar.compressed_record
import graph.offdiag.schur.source.terminal
import graph.finite.exceptional_count

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource BoundedProfile
open MultiWalkSource.RawCleanUnitState
open SourceRecord (runLabelNormalizer runLabelNormalizer_pos)
variable {I : Type} [Fintype I] {d m N : ℕ}

noncomputable local instance scalar87ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile I B) := Fintype.ofFinite _

noncomputable def scalarTerminalLengthHorizon (τ : I → FramedShape) (v : ℕ) : ℕ :=
  8*(∑b : I,(τ b).squares)+9*Fintype.card I+612*v
noncomputable def scalarTerminalRunHorizon (τ : I → FramedShape) (v : ℕ) : ℕ :=
  2*(∑b : I,(τ b).squares)+3*Fintype.card I+153*v
noncomputable def scalarTerminalRowHorizon (τ : I → FramedShape) (v : ℕ) : ℕ :=
  (∑b : I,(τ b).squares)+scalarTerminalLengthHorizon τ v+Fintype.card I

/-- The actual mixed terminal keeps its original sector and its OWN raw
excess. There is no tracefree no-single-root predicate in this domain. -/
noncomputable def ScalarTerminalPredicate (τ : I → FramedShape) (s : I → Fin 2)
    (q v d m : ℕ) (X : SourceClean.State τ s N) : Prop :=
  (∀i,X.units i=0) ∧ Nonempty (SourceClean.Numeric τ s X d m) ∧
    SourceClean.Reduced τ s X ∧
      scalarOwnExcess τ X.length s (SourceClean.actualRaw τ s X) q=v
abbrev ScalarTerminalLayer (τ : I → FramedShape) (s : I → Fin 2)
    (q v N d m : ℕ) :=
  {X : SourceClean.State τ s N //ScalarTerminalPredicate τ s q v d m X}
abbrev ScalarFixedTerminalLayer (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q v N d m : ℕ) :=
  {T : ScalarTerminalLayer τ s q v N d m //T.val.length=l}

theorem scalarTerminalLayer_length_le (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v N d m : ℕ)
    (hcopies : Fintype.card I=2*q) (T : ScalarTerminalLayer τ s q v N d m) :
    (∑b : I,T.val.length b)  ≤  scalarTerminalLengthHorizon τ v := by
  obtain ⟨Y⟩ := T.property.2.1
  have h := ScalarSourceDirty.no_units_length_le_scalar_excess τ s T.val Y hshape
    T.property.2.2.1 q hcopies T.property.1
  simpa only [T.property.2.2.2,scalarTerminalLengthHorizon] using h

theorem scalarTerminalLayer_runs_le (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v N d m : ℕ)
    (hcopies : Fintype.card I=2*q) (T : ScalarTerminalLayer τ s q v N d m) :
    N  ≤  scalarTerminalRunHorizon τ v := by
  obtain ⟨Y⟩ := T.property.2.1
  have h := ScalarSourceDirty.cleanRunLabels_le_scalar_excess τ T.val.length s T.val.raw Y hshape
    T.property.2.2.1.1 T.property.2.2.1.2 q hcopies T.val.labels
  change N ≤ 2*(∑b : I,(τ b).squares)+3*Fintype.card I+
    153*scalarOwnExcess τ T.val.length s (SourceClean.actualRaw τ s T.val) q at h
  simpa only [T.property.2.2.2,scalarTerminalRunHorizon] using h

abbrev ScalarNativeRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q v d m : ℕ) :=
  {Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l //
    ScalarOccupiedReduced τ l s d m (MultiWalkChart.rawPairingEquiv τ s l Q) ∧
      scalarOwnExcess τ l s (MultiWalkChart.rawPairingEquiv τ s l Q) q=v}

noncomputable def scalarNativeActualEquiv (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u d m : ℕ) : ScalarNativeRaw τ l s q u d m ≃ ScalarReducedRawLayer τ l s q u d m where
  toFun Q := ⟨⟨MultiWalkChart.rawPairingEquiv τ s l Q.val,Q.property.1⟩,Q.property.2⟩
  invFun P := ⟨(MultiWalkChart.rawPairingEquiv τ s l).symm P.val.val,by
    simpa only [Equiv.apply_symm_apply,scalarOwnExcess] using And.intro P.val.property P.property⟩
  left_inv Q := Subtype.ext ((MultiWalkChart.rawPairingEquiv τ s l).symm_apply_apply Q.val)
  right_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    exact (MultiWalkChart.rawPairingEquiv τ s l).apply_symm_apply P.val.val

noncomputable local instance terminalNativeLayerFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u d m : ℕ) : Fintype (ScalarNativeRaw τ l s q u d m) := Fintype.ofFinite _
noncomputable local instance terminalNativeLabelsFintype (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u d m N : ℕ) (Q : ScalarNativeRaw τ l s q u d m) :
    Fintype (CleanRunLabels (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l Q.val N) := Fintype.ofFinite _

private theorem nativeLayer_rows (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m : ℕ)
    (Q : ScalarNativeRaw τ l s q u d m) :
    NoSingletonRows (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l Q.val := by
  obtain ⟨Y⟩ := Q.property.1.1
  have h := (Stationary.GeneratedLabels.common_reduced_domain τ l s
    (MultiWalkChart.rawPairingEquiv τ s l Q.val) Y hshape
      Q.property.1.2.1 Q.property.1.2.2).1
  unfold NoSingletonRows NoSingletonPhysicalRows at *
  rw [MultiWalkChart.rowSetoid_eq]
  exact h

private noncomputable def fixedTerminalNativeRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u N d m : ℕ) (T : ScalarFixedTerminalLayer τ l s q u N d m) : ScalarNativeRaw τ l s q u d m := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    exact ⟨Q,⟨hX.2.1,hX.2.2.1.1,hX.2.2.1.2⟩,hX.2.2.2⟩

private noncomputable def fixedTerminalLabels (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u N d m : ℕ) (T : ScalarFixedTerminalLayer τ l s q u N d m) :
    CleanRunLabels (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ)
      l (fixedTerminalNativeRaw τ l s q u N d m T).val N := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    exact E

private noncomputable def fixedTerminalCode (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q u N d m : ℕ) (T : ScalarFixedTerminalLayer τ l s q u N d m) :
    ΣQ : ScalarNativeRaw τ l s q u d m,
      CleanRunLabels (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) l Q.val N :=
  ⟨fixedTerminalNativeRaw τ l s q u N d m T,fixedTerminalLabels τ l s q u N d m T⟩

private noncomputable def stateOfNativeCode (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (C : ΣQ : ScalarNativeRaw τ l s q u d m,
      CleanRunLabels (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) l Q.val N) : SourceClean.State τ s N :=
  ⟨l,C.1.val,C.2,nativeLayer_rows τ l s hshape q u d m C.1⟩

private theorem fixedTerminalCode_rebuild (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (T : ScalarFixedTerminalLayer τ l s q u N d m) :
    stateOfNativeCode τ l s hshape q u N d m (fixedTerminalCode τ l s q u N d m T)=T.val.val := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

private theorem fixedTerminalCode_injective (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Function.Injective (fixedTerminalCode τ l s q u N d m) := by
  intro T U h
  apply Subtype.ext
  apply Subtype.ext
  exact (fixedTerminalCode_rebuild τ l s hshape q u N d m T).symm.trans
    ((congrArg (stateOfNativeCode τ l s hshape q u N d m) h).trans
      (fixedTerminalCode_rebuild τ l s hshape q u N d m U))

theorem scalarFixedTerminalLayer_finite (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Finite (ScalarFixedTerminalLayer τ l s q u N d m) :=
  Finite.of_injective (fixedTerminalCode τ l s q u N d m)
    (fixedTerminalCode_injective τ l s hshape q u N d m)

noncomputable def scalarNormalizedRunLabelCard (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) (N : ℕ) : ℝ :=
  (Nat.card (CleanRunLabels (MultiWalkChart.sourceDegree τ s)
    (MultiWalkChart.sourceAttachment τ) l Q N) : ℝ)/runLabelNormalizer N

theorem normalizedRunLabelCard_eq_indicator (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) (N : ℕ) :
    scalarNormalizedRunLabelCard τ l s Q N=
      if N=cleanRunCount (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) l Q then 1 else 0 := by
  unfold scalarNormalizedRunLabelCard
  rw [cleanRunLabels_card_at]
  split_ifs
  · exact div_self (ne_of_gt (runLabelNormalizer_pos N))
  · simp only [Nat.cast_zero,zero_div]

/-- The unique run index is summed, not bounded independently. Hence
there is NO extra factor counting possible N values after normalization. -/
theorem scalarSum_normalizedRunLabelCard_le_one (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (Q : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) (M : ℕ) :
    (∑N∈Finset.range (M+1),scalarNormalizedRunLabelCard τ l s Q N)   ≤   1 := by
  simp_rw [normalizedRunLabelCard_eq_indicator]
  let k := cleanRunCount (MultiWalkChart.sourceDegree τ s)
    (MultiWalkChart.sourceAttachment τ) l Q
  change (∑N∈Finset.range (M+1),if N=k then (1 : ℝ) else 0)   ≤   1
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
      have hnk : n  ≠  k := fun h=>hk (h ▸ hn)
      exact ite_eq_right hnk
    rw [hs]
    norm_num

private theorem fixedTerminalLayer_card_le_labels87 (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ) :
    Nat.card (ScalarFixedTerminalLayer τ l s q u N d m)   ≤  
      ∑Q : ScalarNativeRaw τ l s q u d m,
        Nat.card (CleanRunLabels (MultiWalkChart.sourceDegree τ s)
          (MultiWalkChart.sourceAttachment τ) l Q.val N) := by
  have h := Nat.card_le_card_of_injective (fixedTerminalCode τ l s q u N d m)
    (fixedTerminalCode_injective τ l s hshape q u N d m)
  simpa only [Nat.card_sigma] using h

/-- ALL run labels, and their unique index, are normalized exactly once
on the same fixed-profile terminal subtype. -/
theorem scalarFixedTerminalLayer_normalized_sum_le_raw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u d m M : ℕ) :
    (∑N∈Finset.range (M+1),
      (Nat.card (ScalarFixedTerminalLayer τ l s q u N d m) : ℝ)/runLabelNormalizer N)   ≤  
        (Nat.card (ScalarReducedRawLayer τ l s q u d m) : ℝ) := by
  have hN (N : ℕ) :
      (Nat.card (ScalarFixedTerminalLayer τ l s q u N d m) : ℝ)/runLabelNormalizer N   ≤  
        ∑Q : ScalarNativeRaw τ l s q u d m,scalarNormalizedRunLabelCard τ l s Q.val N := by
    simp only [scalarNormalizedRunLabelCard]
    rw [←Finset.sum_div]
    apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
    exact_mod_cast fixedTerminalLayer_card_le_labels87 τ l s hshape q u N d m
  calc
    _  ≤  ∑N∈Finset.range (M+1),∑Q : ScalarNativeRaw τ l s q u d m,
        scalarNormalizedRunLabelCard τ l s Q.val N := Finset.sum_le_sum (fun N _=>hN N)
    _=∑Q : ScalarNativeRaw τ l s q u d m,
        ∑N∈Finset.range (M+1),scalarNormalizedRunLabelCard τ l s Q.val N := Finset.sum_comm
    _  ≤  ∑_Q : ScalarNativeRaw τ l s q u d m,(1 : ℝ) :=
      Finset.sum_le_sum (fun Q _=>scalarSum_normalizedRunLabelCard_le_one τ l s Q.val M)
    _=(Nat.card (ScalarNativeRaw τ l s q u d m) : ℝ) := by simp [Nat.card_eq_fintype_card]
    _=(Nat.card (ScalarReducedRawLayer τ l s q u d m) : ℝ) := by
      rw [Nat.card_congr (scalarNativeActualEquiv τ l s q u d m)]

/-- Public physical raw decoder for Sector's profile-local weights. -/
noncomputable def scalarFixedTerminalRaw (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q v N d m : ℕ) (T : ScalarFixedTerminalLayer τ l s q v N d m) :
    ScalarReducedRawLayer τ l s q v d m :=
  scalarNativeActualEquiv τ l s q v d m (fixedTerminalNativeRaw τ l s q v N d m T)

noncomputable def scalarTerminalLengthEquiv (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (hcopies : Fintype.card I=2*q) :
    ScalarTerminalLayer τ s q u N d m ≃
      Σl : BoundedNatProfile I (scalarTerminalLengthHorizon τ u),ScalarFixedTerminalLayer τ l.val s q u N d m where
  toFun T := ⟨⟨T.val.length,scalarTerminalLayer_length_le τ s hshape q u N d m hcopies T⟩,⟨T,rfl⟩⟩
  invFun Z := Z.2.val
  left_inv _ := rfl
  right_inv Z := by rcases Z with ⟨⟨l,hl⟩,T,hT⟩;cases hT;rfl

theorem scalarTerminalLayer_finite (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q u N d m : ℕ)
    (hcopies : Fintype.card I=2*q) : Finite (ScalarTerminalLayer τ s q u N d m) := by
  let : ∀l : BoundedNatProfile I (scalarTerminalLengthHorizon τ u),
      Finite (ScalarFixedTerminalLayer τ l.val s q u N d m) :=
    fun l=>scalarFixedTerminalLayer_finite τ l.val s hshape q u N d m
  exact Finite.of_injective (scalarTerminalLengthEquiv τ s hshape q u N d m hcopies)
    (scalarTerminalLengthEquiv τ s hshape q u N d m hcopies).injective

/-- Actual complete finite terminal count. The completion factor remains
at its ACTUAL length profile; physical/aspect cancellation can be applied
before summing those profiles. No Rmax completion replacement occurs. -/
theorem scalarTerminalLayer_normalized_sum_le_profile_records
    (τ : I → FramedShape) (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b))
    (q u d m M : ℕ) (hcopies : Fintype.card I=2*q) :
    (∑N∈Finset.range (M+1),(Nat.card (ScalarTerminalLayer τ s q u N d m) : ℝ)/runLabelNormalizer N)   ≤  
      ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ u),
        (scalarRootRecordPool τ l.val s (1116*u) : ℝ)*
          (2 : ℝ)^(Nat.card (Row τ l.val)/2) := by
  let : ∀(N : ℕ) (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ u)),
      Finite (ScalarFixedTerminalLayer τ l.val s q u N d m) :=
    fun N l=>scalarFixedTerminalLayer_finite τ l.val s hshape q u N d m
  have hcard (N : ℕ) : (Nat.card (ScalarTerminalLayer τ s q u N d m) : ℝ)=
      ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ u),
        (Nat.card (ScalarFixedTerminalLayer τ l.val s q u N d m) : ℝ) := by
    exact_mod_cast (show Nat.card (ScalarTerminalLayer τ s q u N d m)=
      ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ u),
        Nat.card (ScalarFixedTerminalLayer τ l.val s q u N d m) by
      rw [Nat.card_congr (scalarTerminalLengthEquiv τ s hshape q u N d m hcopies),Nat.card_sigma])
  simp_rw [hcard,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  apply (scalarFixedTerminalLayer_normalized_sum_le_raw τ l.val s hshape q u d m M).trans
  exact_mod_cast scalarReducedRaw_card_le τ l.val s hshape q u d m hcopies

noncomputable def scalarTerminalAddressPool (τ : I → FramedShape) (v : ℕ) : ℕ :=
  (scalarTerminalRowHorizon τ v+1)^(1116*v)*
    (4*scalarTerminalRowHorizon τ v+1)^(4464*v)*
      (2*Fintype.card I+1)^(Fintype.card I)

theorem scalarRootRecordPool_le_terminalAddressPool (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀b,ProperHorizontalShape (τ b)) (v : ℕ)
    (hl : (∑b : I,l b)  ≤  scalarTerminalLengthHorizon τ v) :
    scalarRootRecordPool τ l s (1116*v)  ≤  scalarTerminalAddressPool τ v := by
  have hR : Nat.card (Row τ l)  ≤  scalarTerminalRowHorizon τ v := by
    rw [schurPhysicalRow_card]
    unfold scalarTerminalRowHorizon
    omega
  have hK : Nat.card (Slot τ l s)  ≤  4*scalarTerminalRowHorizon τ v :=
    (scalarSlots_card_le_four_rows τ l s hshape).trans (Nat.mul_le_mul_left 4 hR)
  unfold scalarRootRecordPool scalarTerminalAddressPool
  have hI : Nat.card I=Fintype.card I := Nat.card_eq_fintype_card
  rw [hI]
  have he : 4*(1116*v)=4464*v := by omega
  rw [he]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.add_le_add_right hR 1) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right hK 1) _))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.ScalarSourceRecord
