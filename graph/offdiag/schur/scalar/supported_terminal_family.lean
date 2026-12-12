import graph.offdiag.schur.scalar.terminal_normalized_count
import graph.offdiag.schur.source.clean_response_boxes
import graph.offdiag.schur.root.inverse

open MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.TerminalSupport
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse
open ScalarSourceRecord SourceClean.ResponseBoxes MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open SourceRecord (runLabelNormalizer runLabelNormalizer_pos)
variable {I : Type} [Fintype I] {N M d m : ℕ}

noncomputable local instance scalarSupport87DecidableEq : DecidableEq I := Classical.decEq _
noncomputable local instance scalarSupport87BoundedFintype (τ : I → FramedShape)
    (s : I → Fin 2) (N M : ℕ) : Fintype (BoundedSourceTerminal τ s N M) := Fintype.ofFinite _
noncomputable local instance scalarSupport87ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile I B) := Fintype.ofFinite _

/-- The cap is computed directly on the FINAL bounded terminal raw. -/
noncomputable def scalarTerminalOwnExcessCap (τ : I → FramedShape) (q M : ℕ) : ℕ :=
  2*((∑b : I,(τ b).squares)+Fintype.card I*M+Fintype.card I)+q

abbrev ScalarSupportedBoundedTerminal (τ : I → FramedShape) (s : I → Fin 2)
    (N M d m : ℕ) :=
  {T : BoundedSourceTerminal τ s N M //
    SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)  ≠  0}

/-- Nonempty numerical support and both selectors come from this COMPLETE
none palette, without a tracefree root-component support restriction. -/
theorem scalarSignedMass_ne_zero_support (τ : I → FramedShape) (s : I → Fin 2)
    (X : SourceClean.State τ s N)
    (h : SourceClean.signedMass (d:=d) (m:=m) τ s X (fun _=>none)  ≠  0) :
    Nonempty (SourceClean.Numeric τ s X d m) ∧ SourceClean.Reduced τ s X := by
  have hr : SourceClean.Reduced τ s X := by
    by_contra hn
    apply h
    simp only [SourceClean.signedMass,SourceClean.reducedLabelSum,hn,ite_false,
      Finset.sum_const_zero,zero_mul]
  have hn : Nonempty (SourceClean.Numeric τ s X d m) := by
    by_contra hn
    let : IsEmpty (SourceClean.Numeric τ s X d m) := ⟨fun Y=>hn ⟨Y⟩⟩
    apply h
    simp only [SourceClean.signedMass,SourceClean.reducedLabelSum,
      Finset.univ_eq_empty,Finset.sum_empty,zero_mul]
  exact ⟨hn,hr⟩

noncomputable def scalarSupportedTerminalState (τ : I → FramedShape) (s : I → Fin 2)
    (T : ScalarSupportedBoundedTerminal τ s N M d m) : SourceClean.State τ s N := T.val.val.val

noncomputable def scalarSupportedTerminalOwnExcess (τ : I → FramedShape) (s : I → Fin 2)
    (q : ℕ) (T : ScalarSupportedBoundedTerminal τ s N M d m) : ℕ :=
  scalarOwnExcess τ (scalarSupportedTerminalState τ s T).length s
    (SourceClean.actualRaw τ s (scalarSupportedTerminalState τ s T)) q

/-- This bound is raw-only. It uses no claimed excess invariance through
leading, singleton or clean stripping. -/
theorem scalarOwnExcess_le_at_length_cap (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (P : RawPairing τ l s) (q M : ℕ) (hl : ∀b,l b  ≤  M) :
    scalarOwnExcess τ l s P q  ≤  scalarTerminalOwnExcessCap τ q M := by
  have hs : (∑b : I,l b)  ≤  Fintype.card I*M := by
    apply (Finset.sum_le_sum (fun b (_ : b∈Finset.univ)=>hl b)).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have hR : Nat.card (Row τ l)  ≤ 
      (∑b : I,(τ b).squares)+Fintype.card I*M+Fintype.card I := by
    rw [schurPhysicalRow_card]
    omega
  unfold scalarOwnExcess mixedRawDimensionDeficit scalarTerminalOwnExcessCap
  omega

theorem scalarSupportedTerminalOwnExcess_le_cap (τ : I → FramedShape) (s : I → Fin 2)
    (q : ℕ) (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    scalarSupportedTerminalOwnExcess τ s q T  ≤  scalarTerminalOwnExcessCap τ q M :=
  scalarOwnExcess_le_at_length_cap τ (scalarSupportedTerminalState τ s T).length s
    (SourceClean.actualRaw τ s (scalarSupportedTerminalState τ s T)) q M T.val.property

noncomputable def scalarSupportedTerminalLayer (τ : I → FramedShape) (s : I → Fin 2)
    (q : ℕ) (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    ScalarTerminalLayer τ s q (scalarSupportedTerminalOwnExcess τ s q T) N d m := by
  have hs := scalarSignedMass_ne_zero_support τ s (scalarSupportedTerminalState τ s T) T.property
  exact ⟨scalarSupportedTerminalState τ s T,T.val.val.property,hs.1,hs.2,rfl⟩

abbrev ScalarTerminalLayerCode (τ : I → FramedShape) (s : I → Fin 2)
    (q E N d m : ℕ) :=
  Σv : Fin (E+1),Σl : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),
    ScalarFixedTerminalLayer τ l.val s q v.val N d m

noncomputable def scalarTerminalLayerCodeState (τ : I → FramedShape) (s : I → Fin 2)
    (q : ℕ) {E : ℕ} (Z : ScalarTerminalLayerCode τ s q E N d m) :
    SourceClean.State τ s N := Z.2.2.val.val

theorem scalarTerminalLayerCode_finite (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q E N d m : ℕ) :
    Finite (ScalarTerminalLayerCode τ s q E N d m) := by
  let (v : Fin (E+1)) (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val)) :
      Finite (ScalarFixedTerminalLayer τ l.val s q v.val N d m) :=
    scalarFixedTerminalLayer_finite τ l.val s hshape q v.val N d m
  infer_instance

noncomputable def scalarSupportedTerminalCode (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    ScalarTerminalLayerCode τ s q (scalarTerminalOwnExcessCap τ q M) N d m := by
  let v : Fin (scalarTerminalOwnExcessCap τ q M+1) :=
    ⟨scalarSupportedTerminalOwnExcess τ s q T,
      Nat.lt_succ_iff.mpr (scalarSupportedTerminalOwnExcess_le_cap τ s q T)⟩
  let t : ScalarTerminalLayer τ s q v.val N d m := scalarSupportedTerminalLayer τ s q T
  exact ⟨v,⟨⟨t.val.length,scalarTerminalLayer_length_le τ s hshape q v.val N d m hcopies t⟩,
    ⟨t,rfl⟩⟩⟩

theorem scalarSupportedTerminalCode_state (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    scalarTerminalLayerCodeState τ s q (scalarSupportedTerminalCode τ s hshape q hcopies T)=
      scalarSupportedTerminalState τ s T := rfl

theorem scalarSupportedTerminalCode_excess (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    (scalarSupportedTerminalCode τ s hshape q hcopies T).1.val=
      scalarSupportedTerminalOwnExcess τ s q T := rfl

theorem scalarSupportedTerminalCode_profile (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    (scalarSupportedTerminalCode τ s hshape q hcopies T).2.1.val=
      (scalarSupportedTerminalState τ s T).length := rfl

theorem scalarSupportedTerminalCode_injective (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q) :
    Function.Injective (scalarSupportedTerminalCode (N:=N) (M:=M) (d:=d) (m:=m)
      τ s hshape q hcopies) := by
  intro T U h
  have hs := congrArg (scalarTerminalLayerCodeState τ s q) h
  change scalarSupportedTerminalState τ s T=scalarSupportedTerminalState τ s U at hs
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hs

/-- The whole NONE palette multiplies the complete signed ORDINARY box. -/
noncomputable def scalarBoundedInverseTerm (τ : I → FramedShape) (s : I → Fin 2)
    (N M d m : ℕ) (γ : ℝ) (cutoff : I → ℕ) (T : BoundedSourceTerminal τ s N M) : ℝ :=
  SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)*
    terminalSourceResponseBox (d:=d) (m:=m) τ s T.val
      (fun i=>mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ)

noncomputable def scalarFixedInverseTerm (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (q v N d m : ℕ) (γ : ℝ) (cutoff : I → ℕ) (M : ℕ)
    (T : ScalarFixedTerminalLayer τ l s q v N d m) : ℝ :=
  SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)*
    terminalSourceResponseBox (d:=d) (m:=m) τ s ⟨T.val.val,T.val.property.1⟩
      (fun i=>mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ)

theorem scalarFixedInverseTerm_eq_bounded_of_state (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (q v N d m : ℕ) (γ : ℝ) (cutoff : I → ℕ) (M : ℕ)
    (T : ScalarFixedTerminalLayer τ l s q v N d m) (B : BoundedSourceTerminal τ s N M)
    (hstate : T.val.val=B.val.val) :
    scalarFixedInverseTerm τ l s q v N d m γ cutoff M T=
      scalarBoundedInverseTerm τ s N M d m γ cutoff B := by
  have ht : (⟨T.val.val,T.val.property.1⟩ : MarkedGapTerminal
      (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) N)=B.val :=
    Subtype.ext hstate
  unfold scalarFixedInverseTerm scalarBoundedInverseTerm
  rw [ht,hstate]

theorem scalarBoundedInverseTerm_eq_zero_of_unsupported (τ : I → FramedShape) (s : I → Fin 2)
    (γ : ℝ) (cutoff : I → ℕ) (T : BoundedSourceTerminal τ s N M)
    (hz : SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)=0) :
    scalarBoundedInverseTerm τ s N M d m γ cutoff T=0 := by
  simp only [scalarBoundedInverseTerm,hz,zero_mul]

noncomputable def scalarTerminalCodeInverseTerm (τ : I → FramedShape) (s : I → Fin 2)
    (q E N d m : ℕ) (γ : ℝ) (cutoff : I → ℕ) (M : ℕ)
    (Z : ScalarTerminalLayerCode τ s q E N d m) : ℝ :=
  scalarFixedInverseTerm τ Z.2.1.val s q Z.1.val N d m γ cutoff M Z.2.2

theorem scalarSupportedTerminalCodeInverseTerm_eq (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (γ : ℝ) (cutoff : I → ℕ) (T : ScalarSupportedBoundedTerminal τ s N M d m) :
    scalarTerminalCodeInverseTerm τ s q (scalarTerminalOwnExcessCap τ q M) N d m γ cutoff M
        (scalarSupportedTerminalCode τ s hshape q hcopies T)=
      scalarBoundedInverseTerm τ s N M d m γ cutoff T.val := by
  apply scalarFixedInverseTerm_eq_bounded_of_state
  exact scalarSupportedTerminalCode_state τ s hshape q hcopies T

/-- Removing empty or unreduced palettes is exact on the full bounded
family; no stronger component support condition is inserted. -/
theorem scalarBoundedInverseTerm_abs_sum_eq_supported (τ : I → FramedShape) (s : I → Fin 2)
    (γ : ℝ) (cutoff : I → ℕ) :
    (∑T : BoundedSourceTerminal τ s N M,|scalarBoundedInverseTerm τ s N M d m γ cutoff T|)=
      ∑T : ScalarSupportedBoundedTerminal τ s N M d m,
        |scalarBoundedInverseTerm τ s N M d m γ cutoff T.val| := by
  calc
    _=∑T : BoundedSourceTerminal τ s N M,
        if SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)  ≠  0
          then |scalarBoundedInverseTerm τ s N M d m γ cutoff T| else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hs : SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)  ≠  0
      · exact (ite_eq_left hs).symm
      · have hz := not_ne_iff.mp hs
        rw [ite_eq_right hs,scalarBoundedInverseTerm_eq_zero_of_unsupported τ s γ cutoff T hz,abs_zero]
    _=_ := Stationary.sum_ite_eq_subtype_real
      (fun T : BoundedSourceTerminal τ s N M=>
        SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)  ≠  0)
      (fun T=>|scalarBoundedInverseTerm τ s N M d m γ cutoff T|)

/-- FIXED N finite-image enlargement, with SAME decoded State. -/
theorem scalarBoundedInverseTerm_abs_sum_le_layers (τ : I → FramedShape) (s : I → Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (γ : ℝ) (cutoff : I → ℕ) :
    letI : ∀(v : Fin (scalarTerminalOwnExcessCap τ q M+1))
        (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val)),
        Fintype (ScalarFixedTerminalLayer τ l.val s q v.val N d m) :=
      fun v l=>@Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l.val s hshape q v.val N d m)
    (∑T : BoundedSourceTerminal τ s N M,|scalarBoundedInverseTerm τ s N M d m γ cutoff T|)  ≤ 
      ∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),
          ∑T : ScalarFixedTerminalLayer τ l.val s q v.val N d m,
            |scalarFixedInverseTerm τ l.val s q v.val N d m γ cutoff M T| := by
  let (v : Fin (scalarTerminalOwnExcessCap τ q M+1))
      (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val)) :
      Fintype (ScalarFixedTerminalLayer τ l.val s q v.val N d m) :=
    @Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l.val s hshape q v.val N d m)
  let : Finite (ScalarTerminalLayerCode τ s q (scalarTerminalOwnExcessCap τ q M) N d m) :=
    scalarTerminalLayerCode_finite τ s hshape q (scalarTerminalOwnExcessCap τ q M) N d m
  let : Fintype (ScalarTerminalLayerCode τ s q (scalarTerminalOwnExcessCap τ q M) N d m) :=
    inferInstance
  let enc := scalarSupportedTerminalCode (N:=N) (M:=M) (d:=d) (m:=m) τ s hshape q hcopies
  let g : ScalarTerminalLayerCode τ s q (scalarTerminalOwnExcessCap τ q M) N d m → ℝ :=
    fun Z=>|scalarTerminalCodeInverseTerm τ s q (scalarTerminalOwnExcessCap τ q M) N d m γ cutoff M Z|
  calc
    _=∑T : ScalarSupportedBoundedTerminal τ s N M d m,
        |scalarBoundedInverseTerm τ s N M d m γ cutoff T.val| :=
      scalarBoundedInverseTerm_abs_sum_eq_supported τ s γ cutoff
    _=∑T : ScalarSupportedBoundedTerminal τ s N M d m,g (enc T) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact congrArg abs (scalarSupportedTerminalCodeInverseTerm_eq τ s hshape q hcopies γ cutoff T).symm
    _=∑Z∈Finset.univ.image enc,g Z :=
      (Finset.sum_image (fun T _ U _ h=>scalarSupportedTerminalCode_injective τ s hshape q hcopies h)).symm
    _  ≤  ∑Z,g Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun Z _ _=>abs_nonneg _)
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Fintype.sum_sigma]
      rfl

/-- Every original sector remains inside its own full signed term. -/
noncomputable def scalarOwnProfileInverseMass (τ : I → FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q v d m D : ℕ) (γ : ℝ)
    (cutoff : I → ℕ) (M : ℕ) : ℝ :=
  letI : ∀(s : I → Fin 2) (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v)) (N : ℕ),
      Fintype (ScalarFixedTerminalLayer τ l.val s q v N d m) :=
    fun s l N=>@Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l.val s hshape q v N d m)
  ∑s : I → Fin 2,∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v),
    ∑N∈Finset.range (D+1),
      (∑T : ScalarFixedTerminalLayer τ l.val s q v N d m,
        |scalarFixedInverseTerm τ l.val s q v N d m γ cutoff M T|)/runLabelNormalizer N

theorem normalized_scalarBounded_abs_sum_le_own_profiles (τ : I → FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q : ℕ) (hcopies : Fintype.card I=2*q)
    (D M : ℕ) (γ : ℝ) (cutoff : I → ℕ) :
    (∑s : I → Fin 2,∑N∈Finset.range (D+1),
      (∑T : BoundedSourceTerminal τ s N M,|scalarBoundedInverseTerm τ s N M d m γ cutoff T|)/
        runLabelNormalizer N)  ≤ 
      ∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        scalarOwnProfileInverseMass τ hshape q v.val d m D γ cutoff M := by
  let (s : I → Fin 2) (v : Fin (scalarTerminalOwnExcessCap τ q M+1))
      (l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val)) (N : ℕ) :
      Fintype (ScalarFixedTerminalLayer τ l.val s q v.val N d m) :=
    @Fintype.ofFinite _ (scalarFixedTerminalLayer_finite τ l.val s hshape q v.val N d m)
  have hdiv (s : I → Fin 2) (N : ℕ) :
      (∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),
          ∑T : ScalarFixedTerminalLayer τ l.val s q v.val N d m,
            |scalarFixedInverseTerm τ l.val s q v.val N d m γ cutoff M T|)/runLabelNormalizer N=
      ∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),
          (∑T : ScalarFixedTerminalLayer τ l.val s q v.val N d m,
            |scalarFixedInverseTerm τ l.val s q v.val N d m γ cutoff M T|)/runLabelNormalizer N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_div]
  calc
    _  ≤  ∑s : I → Fin 2,∑N∈Finset.range (D+1),
        (∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
          ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),
            ∑T : ScalarFixedTerminalLayer τ l.val s q v.val N d m,
              |scalarFixedInverseTerm τ l.val s q v.val N d m γ cutoff M T|)/runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro N hN
      exact (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
        (scalarBoundedInverseTerm_abs_sum_le_layers (N:=N) (M:=M) τ s hshape q hcopies γ cutoff)
    _=∑s : I → Fin 2,∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        ∑l : BoundedNatProfile I (scalarTerminalLengthHorizon τ v.val),∑N∈Finset.range (D+1),
          (∑T : ScalarFixedTerminalLayer τ l.val s q v.val N d m,
            |scalarFixedInverseTerm τ l.val s q v.val N d m γ cutoff M T|)/runLabelNormalizer N := by
      simp_rw [hdiv]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      exact Finset.sum_comm
    _=∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),scalarOwnProfileInverseMass
        τ hshape q v.val d m D γ cutoff M := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rfl

private theorem scalar87_sum_eq_instances {A : Type} {fA gA : Fintype A} (f : A → ℝ) :
    (∑x∈@Finset.univ A fA,f x)=∑x∈@Finset.univ A gA,f x := by
  have hA : fA=gA := Subsingleton.elim _ _
  cases hA
  rfl

/-- The genuine original NONE Gaussian product is enlarged only after its
full signed sector/terminal response. Its run divisor is inserted once. -/
theorem integral_noneInverseProduct_abs_le_own_profiles (τ : I → FramedShape)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (cutoff : I → ℕ) (M : ℕ)
    (hcutoff : ∀b,cutoff b  ≤  M) (hcopies : Fintype.card I=2*q) :
    |∫v : Fin m → Fin d → ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff b)) none (τ b))
        ∂gaussianSample d m|  ≤ 
      ∑v : Fin (scalarTerminalOwnExcessCap τ q M+1),
        scalarOwnProfileInverseMass τ hshape q v.val d m (Fintype.card I*M) γ cutoff M := by
  have hp (b : I) : (mpInversePolynomial γ (cutoff b)).natDegree  ≤  M :=
    (mpInversePolynomial_natDegree_le γ (cutoff b)).trans (hcutoff b)
  have he := integral_sourcePolynomialProduct_eq_physical_terminal_response_boxes
    (m:=m) τ hd hshape hcal (fun b=>mpInversePolynomial γ (cutoff b)) M hp (fun _=>none)
  have he' : (∫v : Fin m → Fin d → ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff b)) none (τ b))
        ∂gaussianSample d m)=
      ∑s : I → Fin 2,∑N∈Finset.range (Fintype.card I*M+1),
        (∑T : BoundedSourceTerminal τ s N M,scalarBoundedInverseTerm τ s N M d m γ cutoff T)/
          runLabelNormalizer N := by
    apply he.trans
    apply Finset.sum_congr rfl
    intro s hs
    let f : ℕ → ℝ := fun N=>
      (∑T : BoundedSourceTerminal τ s N M,scalarBoundedInverseTerm τ s N M d m γ cutoff T)/
        runLabelNormalizer N
    calc
      _=∑n : Fin (Fintype.card I*M+1),f n.val := by
        apply Finset.sum_congr rfl
        intro n hn
        apply congrArg (fun t : ℝ=>t/((2^n.val*n.val.factorial : ℕ) : ℝ))
        exact scalar87_sum_eq_instances
          (fun T : BoundedSourceTerminal τ s n.val M=>
            SourceClean.signedMass (d:=d) (m:=m) τ s T.val.val (fun _=>none)*
              terminalSourceResponseBox (d:=d) (m:=m) τ s T.val
                (fun b=>mpInversePolynomial γ (cutoff b)) M (gramFiniteFeatureScale d*γ))
      _=_ := Fin.sum_univ_eq_sum_range f (Fintype.card I*M+1)
  rw [he']
  calc
    _  ≤  ∑s : I → Fin 2,∑N∈Finset.range (Fintype.card I*M+1),
        |(∑T : BoundedSourceTerminal τ s N M,scalarBoundedInverseTerm τ s N M d m γ cutoff T)/
          runLabelNormalizer N| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun s _=>Finset.abs_sum_le_sum_abs _ _)
    _  ≤  ∑s : I → Fin 2,∑N∈Finset.range (Fintype.card I*M+1),
        (∑T : BoundedSourceTerminal τ s N M,|scalarBoundedInverseTerm τ s N M d m γ cutoff T|)/
          runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro s hs
      apply Finset.sum_le_sum
      intro N hN
      rw [abs_div,abs_of_pos (runLabelNormalizer_pos N)]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      exact Finset.abs_sum_le_sum_abs _ _
    _  ≤  _ := normalized_scalarBounded_abs_sum_le_own_profiles
      τ hshape q hcopies (Fintype.card I*M) M γ cutoff

end EllipsoidFitting.Graph.CompressedLiftGram.SourceScalar.TerminalSupport
