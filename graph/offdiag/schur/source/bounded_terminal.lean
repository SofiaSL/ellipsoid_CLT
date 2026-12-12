import graph.offdiag.schur.source.supported_terminal_layer
import graph.offdiag.schur.source.energy

/-!
# Bounded terminal

This module collects the following parts, each in its own section:

- `bounded_terminal_fixed_sum`
- `bounded_terminal_family_sum`
-/

/-! ## `bounded_terminal_fixed_sum` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse
open MultiWalkSource.RawCleanUnitState SourceRecord SourceClean.ResponseBoxes
open SchurSourcePhysical.Stationary
variable {J : Type} [Fintype J] {N M d m : ℕ}

noncomputable local instance supportedSum81CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
noncomputable local instance supportedSum81BoundedFintype (τ : Copy J  →  FramedShape) (N M : ℕ) :
    Fintype (BoundedSourceTerminal τ (fun _=>0) N M) := Fintype.ofFinite _
noncomputable local instance supportedSum81ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- true retains the original whole-BLOCK gate; false is the genuine mean. -/
noncomputable def boundedTerminalInverseTerm (τ : Copy J  →  FramedShape)
    (N M d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool)
    (T : BoundedSourceTerminal τ (fun _=>0) N M) : ℝ :=
  (if centered then CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ T.val.val
    else CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val)*
      terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0) T.val
        (fun i=>mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ)

noncomputable def layerInverseTerm (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (u N d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ) (centered : Bool)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) : ℝ :=
  if centered then Profile.fixedTerminalEnergyTerm τ l u N d m γ cutoff M T
  else MeanProfile.fixedTerminalMeanEnergyTerm τ l u N d m γ cutoff M T

theorem boundedTerminalInverseTerm_eq_zero_of_unsupported
    (τ : Copy J  →  FramedShape) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool)
    (T : BoundedSourceTerminal τ (fun _=>0) N M)
    (hz : CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val=0) :
    boundedTerminalInverseTerm τ N M d m γ cutoff centered T=0 := by
  cases centered <;>
    simp only [boundedTerminalInverseTerm,CleanResponse.blockPairedSignedMass,
      hz,ite_self,zero_mul]

/-- Equality of State values identifies the zero-unit marked terminals;
all remaining fields are proofs. The ordinary inverse box is unchanged. -/
theorem fixedTerminalInverseResponseBox_eq_of_state
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ)
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m)
    (B : BoundedSourceTerminal τ (fun _=>0) N M) (hstate : T.val.val=B.val.val) :
    fixedTerminalInverseResponseBox τ l (Fintype.card J) u N d m γ cutoff M T=
      terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0) B.val
        (fun i=>mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ) := by
  have ht : (⟨T.val.val,T.val.property.1⟩ :
      MarkedGapTerminal (MultiWalkChart.sourceDegree τ (fun _=>0))
        (MultiWalkChart.sourceAttachment τ) N)=B.val := Subtype.ext hstate
  change terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0) ⟨T.val.val,T.val.property.1⟩
    (fun i=>mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ)=_
  rw [ht]

theorem layerInverseTerm_eq_bounded_of_state
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ)
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ) (centered : Bool)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m)
    (B : BoundedSourceTerminal τ (fun _=>0) N M) (hstate : T.val.val=B.val.val) :
    layerInverseTerm τ l u N d m γ cutoff M centered T=
      boundedTerminalInverseTerm τ N M d m γ cutoff centered B := by
  have hr : SourceClean.Reduced τ (fun _=>0) B.val.val := by
    rw [←hstate]
    exact T.val.property.2.2.1
  have hb := fixedTerminalInverseResponseBox_eq_of_state τ l u N d m γ cutoff M T B hstate
  cases centered
  · change MeanProfile.fixedTerminalMeanEnergyTerm τ l u N d m γ cutoff M T=
      CleanResponse.pairedSignedMass (d:=d) (m:=m) τ B.val.val*_
    unfold MeanProfile.fixedTerminalMeanEnergyTerm
    dsimp only
    rw [hb,hstate]
    simp only [CleanResponse.pairedSignedMass,hr,ite_true]
  · change Profile.fixedTerminalEnergyTerm τ l u N d m γ cutoff M T=
      CleanResponse.blockPairedSignedMass (d:=d) (m:=m) τ B.val.val*_
    unfold Profile.fixedTerminalEnergyTerm
    dsimp only
    rw [hb,hstate]
    unfold CleanResponse.blockPairedSignedMass
    simp only [CleanResponse.pairedSignedMass,hr,ite_true]
    split_ifs <;> simp only [zero_mul]

noncomputable def terminalLayerCodeInverseTerm (τ : Copy J  →  FramedShape)
    (E N d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ) (centered : Bool)
    (Z : TerminalLayerCode τ E N d m) : ℝ :=
  layerInverseTerm τ Z.2.1.val Z.1.val N d m γ cutoff M centered Z.2.2

theorem supportedTerminalCodeInverseTerm_eq
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool)
    (T : SupportedBoundedTerminal τ N M d m) :
    terminalLayerCodeInverseTerm τ (boundedTerminalOwnSurplusCap τ M) N d m
        γ cutoff M centered (supportedTerminalCode τ hd hshape T)=
      boundedTerminalInverseTerm τ N M d m γ cutoff centered T.val := by
  apply layerInverseTerm_eq_bounded_of_state
  exact supportedTerminalCode_state τ hd hshape T

/-- Removing zero palettes is an exact finite equality for both branches. -/
theorem sum_boundedTerminalInverseTerm_abs_eq_supported
    (τ : Copy J  →  FramedShape) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) :
    (∑T : BoundedSourceTerminal τ (fun _=>0) N M,
      |boundedTerminalInverseTerm τ N M d m γ cutoff centered T|)=
      ∑T : SupportedBoundedTerminal τ N M d m,
        |boundedTerminalInverseTerm τ N M d m γ cutoff centered T.val| := by
  calc
    _=∑T : BoundedSourceTerminal τ (fun _=>0) N M,
        if CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val  ≠  0
          then |boundedTerminalInverseTerm τ N M d m γ cutoff centered T| else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hs : CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val  ≠  0
      · exact (ite_eq_left hs).symm
      · have hz : CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val=0 := not_ne_iff.mp hs
        rw [ite_eq_right hs,boundedTerminalInverseTerm_eq_zero_of_unsupported τ γ cutoff centered T hz,abs_zero]
    _=_ := sum_ite_eq_subtype_real
      (fun T : BoundedSourceTerminal τ (fun _=>0) N M =>
        CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val  ≠  0)
      (fun T=>|boundedTerminalInverseTerm τ N M d m γ cutoff centered T|)

/-- FIXED N injection into the SAME-u/profile/State layer. No N-range,
cutoff, query, or profile-cardinality factor is introduced. -/
theorem sum_boundedTerminalInverseTerm_abs_le_layers
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) :
    letI : ∀(u : Fin (boundedTerminalOwnSurplusCap τ M+1))
        (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)),
        Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
      fun u l=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape
        (Fintype.card J) u.val N d m)
    (∑T : BoundedSourceTerminal τ (fun _=>0) N M,
      |boundedTerminalInverseTerm τ N M d m γ cutoff centered T|)  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |layerInverseTerm τ l.val u.val N d m γ cutoff M centered T| := by
  let (u : Fin (boundedTerminalOwnSurplusCap τ M+1))
      (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m)
  let enc := supportedTerminalCode (N:=N) (M:=M) (d:=d) (m:=m) τ hd hshape
  let g : TerminalLayerCode τ (boundedTerminalOwnSurplusCap τ M) N d m  →  ℝ :=
    fun Z=>|terminalLayerCodeInverseTerm τ (boundedTerminalOwnSurplusCap τ M) N d m
      γ cutoff M centered Z|
  calc
    _=∑T : SupportedBoundedTerminal τ N M d m,
        |boundedTerminalInverseTerm τ N M d m γ cutoff centered T.val| :=
      sum_boundedTerminalInverseTerm_abs_eq_supported τ γ cutoff centered
    _=∑T : SupportedBoundedTerminal τ N M d m,g (enc T) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact congrArg abs (supportedTerminalCodeInverseTerm_eq τ hd hshape γ cutoff centered T).symm
    _=∑Z∈Finset.univ.image enc,g Z :=
      (Finset.sum_image (fun T _ U _ h=>supportedTerminalCode_injective τ hd hshape h)).symm
    _ ≤ ∑Z,g Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun Z _ _=>abs_nonneg _)
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Fintype.sum_sigma]
      rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal

end

/-! ## `bounded_terminal_family_sum` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse
open SourceRecord SourceClean.ResponseBoxes
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance supportedFamily81CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
noncomputable local instance supportedFamily81BoundedFintype (τ : Copy J  →  FramedShape) (N M : ℕ) :
    Fintype (BoundedSourceTerminal τ (fun _=>0) N M) := Fintype.ofFinite _
noncomputable local instance supportedFamily81ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- The exact existing centered/mean terminal family, with no new gate. -/
noncomputable def boundedTerminalInverseFamily (τ : Copy J  →  FramedShape)
    (N M d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) : ℝ :=
  if centered then
    CleanResponse.pairedTerminalResponseFamily (d:=d) (m:=m) τ
      (fun i=>mpInversePolynomial γ (cutoff i)) M N (gramFiniteFeatureScale d*γ)
  else
    MeanTerminalFamily.uncenteredPairedTerminalResponseFamily (d:=d) (m:=m) τ
      (fun i=>mpInversePolynomial γ (cutoff i)) M N (gramFiniteFeatureScale d*γ)

theorem boundedTerminalInverseFamily_eq_sum (τ : Copy J  →  FramedShape)
    (N M d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) :
    boundedTerminalInverseFamily τ N M d m γ cutoff centered=
      ∑T : BoundedSourceTerminal τ (fun _=>0) N M,
        boundedTerminalInverseTerm τ N M d m γ cutoff centered T := by
  cases centered <;> rfl

/-- One OWN-u family. The original N range remains inside the sum, and
its unique ALL-label divisor is attached to the same run index. -/
noncomputable def ownProfileInverseMass (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ) (γ : ℝ)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (centered : Bool) : ℝ :=
  letI : ∀(l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ),
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
    fun l N=>@Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape
      (Fintype.card J) u N d m)
  ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
    ∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u N d m,
        |layerInverseTerm τ l.val u N d m γ cutoff M centered T|)/runLabelNormalizer N

/-- Sum the FIXED-N injections, then interchange finite sums. No count of
possible run indices, profiles, cutoffs, or output queries is multiplied in. -/
theorem normalized_boundedTerminal_abs_sum_le_own_profiles
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) :
    (∑N∈Finset.range (D+1),
      (∑T : BoundedSourceTerminal τ (fun _=>0) N M,
        |boundedTerminalInverseTerm τ N M d m γ cutoff centered T|)/runLabelNormalizer N)  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M centered := by
  let (u : Fin (boundedTerminalOwnSurplusCap τ M+1))
      (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)) (N : ℕ) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m)
  have hdiv (N : ℕ) :
      (∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |layerInverseTerm τ l.val u.val N d m γ cutoff M centered T|)/runLabelNormalizer N=
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |layerInverseTerm τ l.val u.val N d m γ cutoff M centered T|)/runLabelNormalizer N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_div]
  calc
    _ ≤ ∑N∈Finset.range (D+1),
        (∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
          ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
            ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
              |layerInverseTerm τ l.val u.val N d m γ cutoff M centered T|)/runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro N hN
      exact (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
        (sum_boundedTerminalInverseTerm_abs_le_layers (N:=N) (M:=M) τ hd hshape γ cutoff centered)
    _=∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑N∈Finset.range (D+1),
            (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
              |layerInverseTerm τ l.val u.val N d m γ cutoff M centered T|)/runLabelNormalizer N := by
      simp_rw [hdiv]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro u hu
      rfl

/-- Absolute value is taken only after each whole signed ordinary box
and complete paired palette, then after the original finite run sum. -/
theorem boundedTerminalInverseFamily_normalized_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (centered : Bool) :
    |∑n : Fin (D+1),boundedTerminalInverseFamily τ n.val M d m γ cutoff centered/
      runLabelNormalizer n.val|  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M centered := by
  let f : ℕ  →  ℝ := fun N=>boundedTerminalInverseFamily τ N M d m γ cutoff centered/
    runLabelNormalizer N
  change |∑n : Fin (D+1),f n.val|  ≤  _
  rw [Fin.sum_univ_eq_sum_range f (D+1)]
  calc
    _ ≤ ∑N∈Finset.range (D+1),|f N| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑N∈Finset.range (D+1),
        (∑T : BoundedSourceTerminal τ (fun _=>0) N M,
          |boundedTerminalInverseTerm τ N M d m γ cutoff centered T|)/runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro N hN
      dsimp only [f]
      rw [abs_div,abs_of_pos (runLabelNormalizer_pos N)]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      rw [boundedTerminalInverseFamily_eq_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := normalized_boundedTerminal_abs_sum_le_own_profiles τ hd hshape D M γ cutoff centered

/-- The centered family retains its genuine whole-BLOCK gate. -/
theorem centered_terminal_response_family_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) :
    |∑n : Fin (D+1),CleanResponse.pairedTerminalResponseFamily (d:=d) (m:=m) τ
        (fun i=>mpInversePolynomial γ (cutoff i)) M n.val (gramFiniteFeatureScale d*γ)/
      runLabelNormalizer n.val|  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M true :=
  boundedTerminalInverseFamily_normalized_abs_le_own_profiles τ hd hshape D M γ cutoff true

/-- The uncentered family is separate and uses the same supported-layer
injection, without imposing or discarding a BLOCK gate. -/
theorem mean_terminal_response_family_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hd : d  ≠  0) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) :
    |∑n : Fin (D+1),MeanTerminalFamily.uncenteredPairedTerminalResponseFamily (d:=d) (m:=m) τ
        (fun i=>mpInversePolynomial γ (cutoff i)) M n.val (gramFiniteFeatureScale d*γ)/
      runLabelNormalizer n.val|  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M false :=
  boundedTerminalInverseFamily_normalized_abs_le_own_profiles τ hd hshape D M γ cutoff false

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.SupportedTerminal

end
