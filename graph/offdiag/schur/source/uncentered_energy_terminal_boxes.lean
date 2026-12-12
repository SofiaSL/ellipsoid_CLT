import graph.offdiag.schur.source.clean_response_boxes
import graph.offdiag.schur.source.terminal
import graph.offdiag.schur.tracefree_sector_sum
import graph.offdiag.schur.surviving
import graph.offdiag.schur.component.dimension_mass
import graph.offdiag.schur.source.paired_clean_response

/-!
# Uncentered energy terminal boxes

This module collects the following parts, each in its own section:

- `tracefree_centered_support`
- `uncentered_energy_terminal_boxes`
-/

/-! ## `tracefree_centered_support` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.CenteredSupport
open InitialWrapHermite HorizontalSpaceSupport GramRankOne MPInverse MultiWalkSource
open MultiWalkSource.RawCleanUnitState ResponseBoxes
variable {I : Type} [Fintype I] {N d m : ℕ}
variable (τ : I  →  FramedShape)

noncomputable local instance sourceSupport79TerminalFintype (s : I  →  Fin 2) (N M : ℕ) :
    Fintype (BoundedSourceTerminal τ s N M) := Fintype.ofFinite _

/-- The inactive tracefree sector is zero at every actual numerical label,
by the strict original projector coefficient; no palette is enlarged. -/
theorem rootWeight_traceFree_zero_of_inactive (s : I  →  Fin 2) (X : State τ s N)
    (a : Fin d) (b : I) (hb : s b  ≠  0) (Y : Numeric τ s X d m) :
    rootWeight (m:=m) τ s X (fun _=>some a) Y=0 := by
  change schurSourceProjectedCoefficient (fun _ : I=>some a)
    (fun c=>(s c,Y.circle (Quotient.mk _ (.inr (.inr c)))))=0
  exact schurSourceProjectedCoefficient_zero_of_inactive a _ b hb

theorem signedMass_traceFree_zero_of_inactive (s : I  →  Fin 2) (X : State τ s N)
    (a : Fin d) (hs : s  ≠  fun _=>0) :
    signedMass (m:=m) τ s X (fun _=>some a)=0 := by
  have hbad : ∃b : I,s b  ≠  0 := by
    by_contra hn
    apply hs
    funext b
    by_contra hb
    exact hn ⟨b,hb⟩
  obtain ⟨b,hb⟩ := hbad
  have hz (Y : Numeric τ s X d m) : rootWeight τ s X (fun _=>some a) Y=0 :=
    rootWeight_traceFree_zero_of_inactive τ s X a b hb Y
  unfold signedMass reducedLabelSum
  simp only [hz,ite_self,Finset.sum_const_zero,zero_mul]

/-- This finite identity removes inactive sectors with their true zero
weight, retaining arbitrary literal terminal multipliers and all signs. -/
theorem sum_terminal_traceFree_sectors_eq_active (a : Fin d) (M : ℕ)
    (F : ∀s : I  →  Fin 2,BoundedSourceTerminal τ s N M  →  ℝ) :
    (∑s : I  →  Fin 2,∑T : BoundedSourceTerminal τ s N M,
      signedMass (m:=m) τ s T.val.val (fun _=>some a)*F s T)=
      ∑T : BoundedSourceTerminal τ (fun _=>0) N M,
        signedMass (m:=m) τ (fun _=>0) T.val.val (fun _=>some a)*F (fun _=>0) T := by
  apply Finset.sum_eq_single (fun _ : I=>(0 : Fin 2))
  · intro s hs hne
    apply Finset.sum_eq_zero
    intro T hT
    rw [signedMass_traceFree_zero_of_inactive τ s T.val.val a hne,zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- At the actual active sector, the root coefficient is exactly the
frozen generated tracefree coefficient on the SAME quotient palette. -/
theorem rootWeight_traceFree_active_eq_generated (X : State τ (fun _=>0) N)
    (a : Fin d) (Y : Numeric τ (fun _=>0) X d m) :
    rootWeight τ (fun _=>0) X (fun _=>some a) Y=generatedRootCoefficient Y a := by
  simp only [rootWeight,schurSourceProjectedRootWeight,ite_true,
    generatedRootCoefficient,rootCircleClass]

/-- The true complete generated-label sum, not any individual Wick label,
is what vanishes for a one-root component. The same raw/root classes remain. -/
theorem signedMass_traceFree_zero_of_single_root_component
    (hd : d  ≠  0) (X : State τ (fun _=>0) N) (a : Fin d)
    (hP : HasSingleRootConstraintComponent τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X)) :
    signedMass (m:=m) τ (fun _=>0) X (fun _=>some a)=0 := by
  obtain ⟨K,b0,hSingle⟩ := hP
  have hz := generatedRootCoefficient_sum_eq_zero_of_single_root_component (m:=m)
    hd τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X) K b0 hSingle a
  have he (Y : Numeric τ (fun _=>0) X d m) :
      rootWeight τ (fun _=>0) X (fun _=>some a) Y=generatedRootCoefficient Y a :=
    rootWeight_traceFree_active_eq_generated τ X a Y
  by_cases hr : Reduced τ (fun _=>0) X
  · unfold signedMass reducedLabelSum
    simp only [ite_eq_left hr]
    simp_rw [he]
    rw [hz,zero_mul]
  · simp only [signedMass,reducedLabelSum,ite_eq_right hr,Finset.sum_const_zero,zero_mul]

theorem signedMass_zero_of_not_numeric (s : I  →  Fin 2) (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d)
    (hX : ¬Nonempty (Numeric τ s X d m)) : signedMass (m:=m) τ s X kind=0 := by
  let : IsEmpty (Numeric τ s X d m) := not_nonempty_iff.mp hX
  simp only [signedMass,reducedLabelSum,Finset.univ_eq_empty,Finset.sum_empty,zero_mul]

theorem signedMass_zero_of_not_reduced (s : I  →  Fin 2) (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d)
    (hX : ¬Reduced τ s X) : signedMass (m:=m) τ s X kind=0 := by
  simp only [signedMass,reducedLabelSum,ite_eq_right hX,Finset.sum_const_zero,zero_mul]

/-- The genuine counted support, imposed only after the WHOLE signed
numerical label sum: proper labels, both actual selectors, and no singleton
root constraint component. This predicate has no numerical bound field. -/
noncomputable def CenteredTerminalSupport (X : State τ (fun _=>0) N) (d m : ℕ) : Prop :=
  Nonempty (Numeric τ (fun _=>0) X d m) ∧ Reduced τ (fun _=>0) X ∧
    ¬HasSingleRootConstraintComponent τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X)

theorem centeredTerminalSupport_of_signedMass_ne_zero
    (hd : d  ≠  0) (X : State τ (fun _=>0) N) (a : Fin d)
    (hX : signedMass (m:=m) τ (fun _=>0) X (fun _=>some a)  ≠  0) :
    CenteredTerminalSupport τ X d m := by
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    exact hX (signedMass_zero_of_not_numeric τ (fun _=>0) X (fun _=>some a) hn)
  · by_contra hn
    exact hX (signedMass_zero_of_not_reduced τ (fun _=>0) X (fun _=>some a) hn)
  · intro hP
    exact hX (signedMass_traceFree_zero_of_single_root_component τ hd X a hP)

theorem signedMass_traceFree_zero_off_centered_support
    (hd : d  ≠  0) (X : State τ (fun _=>0) N) (a : Fin d)
    (hX : ¬CenteredTerminalSupport τ X d m) :
    signedMass (m:=m) τ (fun _=>0) X (fun _=>some a)=0 := by
  by_contra hn
  exact hX (centeredTerminalSupport_of_signedMass_ne_zero τ hd X a hn)

abbrev BoundedCenteredTerminal (N M d m : ℕ) :=
  {T : BoundedSourceTerminal τ (fun _=>0) N M //CenteredTerminalSupport τ T.val.val d m}

/-- Exact true-centered restriction of the active terminal sum. The
complement has zero COMPLETE palette mass, not pointwise zero labels. -/
theorem sum_active_terminals_eq_centered (hd : d  ≠  0) (a : Fin d) (M : ℕ)
    (F : BoundedSourceTerminal τ (fun _=>0) N M  →  ℝ) :
    (∑T : BoundedSourceTerminal τ (fun _=>0) N M,
      signedMass (m:=m) τ (fun _=>0) T.val.val (fun _=>some a)*F T)=
      ∑T : BoundedCenteredTerminal τ N M d m,
        signedMass (m:=m) τ (fun _=>0) T.val.val.val (fun _=>some a)*F T.val := by
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun T : BoundedSourceTerminal τ (fun _=>0) N M=>CenteredTerminalSupport τ T.val.val d m)
    (fun T : BoundedSourceTerminal τ (fun _=>0) N M=>
      signedMass (m:=m) τ (fun _=>0) T.val.val (fun _=>some a)*F T)
  have hz : (∑T : {T : BoundedSourceTerminal τ (fun _=>0) N M //
      ¬CenteredTerminalSupport τ T.val.val d m},
        signedMass (m:=m) τ (fun _=>0) T.val.val.val (fun _=>some a)*F T.val)=0 := by
    apply Finset.sum_eq_zero
    intro T hT
    rw [signedMass_traceFree_zero_off_centered_support τ hd T.val.val.val a T.property,zero_mul]
  rw [hz,add_zero] at hs
  exact hs.symm

/-- COMPLETE actual Gaussian source identity on precisely the centered,
proper, all-active terminal domain. Every label normalization occurs once. -/
theorem integral_traceFreeSourcePolynomialProduct_eq_centered_terminal_boxes
    (hd : d  ≠  0) (hshape : ∀b,ProperHorizontalShape (τ b))
    (p : I  →  Polynomial ℝ) (M : ℕ) (hp : ∀b,(p b).natDegree  ≤  M) (a : Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (p b) (some a) (τ b)) ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card I*M+1),
        (∑T : BoundedCenteredTerminal τ n.val M d m,
          signedMass (m:=m) τ (fun _=>0) T.val.val.val (fun _=>some a)*
            terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0) T.val.val p M (2*orientedUnitMass d m))/
              ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  rw [integral_sourcePolynomialProduct_eq_terminal_response_boxes τ hd hshape p M hp
    (fun _=>some a),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [←Finset.sum_div]
  congr 1
  rw [sum_terminal_traceFree_sectors_eq_active τ a M]
  exact sum_active_terminals_eq_centered τ hd a M _

/-- Same actual identity at the literal physical W=a_feature*gamma.
The ordinary source base stays sum terminal.length, without a ROOT shift. -/
theorem integral_traceFreeSourcePolynomialProduct_eq_physical_centered_terminal_boxes
    (hd : 0 < d) (hshape : ∀b,ProperHorizontalShape (τ b))
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : I  →  Polynomial ℝ) (M : ℕ) (hp : ∀b,(p b).natDegree  ≤  M) (a : Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (∏b : I,diagonalSchurSourcePolynomial v (p b) (some a) (τ b)) ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card I*M+1),
        (∑T : BoundedCenteredTerminal τ n.val M d m,
          signedMass (m:=m) τ (fun _=>0) T.val.val.val (fun _=>some a)*
            terminalSourceResponseBox (d:=d) (m:=m) τ (fun _=>0) T.val.val p M (gramFiniteFeatureScale d*γ))/
              ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have h := integral_traceFreeSourcePolynomialProduct_eq_centered_terminal_boxes (m:=m)
    τ hd.ne' hshape p M hp a
  simpa only [source_two_orientedUnitMass_eq_physical hd hcal] using h

/-- Actual signed terminal palette bound. The strict SAME-raw component
mass theorem supplies the dimension/aspect factors; neither is assumed. -/
theorem signedMass_traceFree_abs_le_component_dimension
    (hd : 0 < d) {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (X : State τ (fun _=>0) N) (a : Fin d) (hX : CenteredTerminalSupport τ X d m) :
    |signedMass (m:=m) τ (fun _=>0) X (fun _=>some a)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X))))*
        (d : ℝ)^(1-generatedComponentDeficit τ X.length (fun _=>0) (actualRaw τ (fun _=>0) X)) := by
  let P := actualRaw τ (fun _=>0) X
  let E : SameRawLabels τ X.length (fun _=>0) P d m ≃ Numeric τ (fun _=>0) X d m :=
    sameRawGeneratedLabelsEquiv
  have he := E.sum_comp (fun Y : Numeric τ (fun _=>0) X d m=>generatedRootCoefficient Y a)
  change (∑Y : SameRawLabels τ X.length (fun _=>0) P d m,
      ∏b : I,traceFreeDiagonalWeight a (Y.rootCircle b))=
        ∑Y : Numeric τ (fun _=>0) X d m,generatedRootCoefficient Y a at he
  have hm := sameRaw_component_normalized_mass_le τ X.length (fun _=>0) P hd hcal hX.2.2 a
  rw [he] at hm
  have hs : signedMass (m:=m) τ (fun _=>0) X (fun _=>some a)=
      (∑Y : Numeric τ (fun _=>0) X d m,generatedRootCoefficient Y a)*
        (d : ℝ)⁻¹^(2*Nat.card (Row τ X.length)) := by
    unfold signedMass reducedLabelSum
    simp only [ite_eq_left hX.2.1]
    simp_rw [rootWeight_traceFree_active_eq_generated]
  have hpow : 0 ≤ (d : ℝ)⁻¹^(2*Nat.card (Row τ X.length)) :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _
  rw [hs,abs_mul,abs_of_nonneg hpow]
  simpa only [schurPhysicalRow_card] using hm

/-- Every surviving bounded terminal has its literal OWN-surplus layer.
The original State, raw, run index, and ALL run labels are unchanged. -/
noncomputable def centeredTerminalToOwnLayer (q N M d m : ℕ)
    (T : BoundedCenteredTerminal τ N M d m) :
    Σu : ℕ,SourceRecord.TerminalLayer τ q u N d m :=
  ⟨SourceRecord.recordSurplus τ T.val.val.val.length
      (actualRaw τ (fun _=>0) T.val.val.val) q,
    ⟨T.val.val.val,⟨T.val.val.property,T.property.1,T.property.2.1,T.property.2.2,rfl⟩⟩⟩

theorem centeredTerminalToOwnLayer_state (q N M d m : ℕ)
    (T : BoundedCenteredTerminal τ N M d m) :
    (centeredTerminalToOwnLayer τ q N M d m T).2.val=T.val.val.val := rfl

theorem centeredTerminalToOwnLayer_injective (q N M d m : ℕ) :
    Function.Injective (centeredTerminalToOwnLayer τ q N M d m) := by
  intro T U h
  have hh := congrArg (fun C : Σu : ℕ,SourceRecord.TerminalLayer τ q u N d m=>C.2.val) h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hh

/-- The layer parameter is not an arbitrary classification tag: on the
SAME genuine proper/centered raw, its integer value equals Delta-q-1. -/
theorem centeredTerminalToOwnLayer_surplus_spec
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q N M d m : ℕ)
    (hcopies : Fintype.card I=2*q) (T : BoundedCenteredTerminal τ N M d m) :
    ((centeredTerminalToOwnLayer τ q N M d m T).1 : ℤ)=
      generatedComponentDeficit τ T.val.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val.val)-(q : ℤ)-1 := by
  let X := T.val.val.val
  let P : SourceRecord.OccupiedActualReducedRaw τ X.length d m :=
    ⟨actualRaw τ (fun _=>0) X,T.property.1,T.property.2.1.1,T.property.2.1.2⟩
  exact SourceRecord.recordSurplus_spec τ X.length hshape P q hcopies T.property.2.2

/-- On the literal OWN layer, the actual palette has the exact power
-dimension(q+u). This connects the support identity to the weighted count
without discarding its SAME-raw aspect factor. -/
theorem boundedCenteredTerminal_signedMass_abs_le_own_dimension
    (hshape : ∀b,ProperHorizontalShape (τ b)) (q N M d m : ℕ)
    (hcopies : Fintype.card I=2*q) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (T : BoundedCenteredTerminal τ N M d m) (a : Fin d) :
    |signedMass (m:=m) τ (fun _=>0) T.val.val.val (fun _=>some a)|  ≤ 
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val.val))))*
      (d : ℝ)^(-((q : ℤ)+((centeredTerminalToOwnLayer τ q N M d m T).1 : ℤ))) := by
  have hm := signedMass_traceFree_abs_le_component_dimension τ hd hcal T.val.val.val a T.property
  have hu := centeredTerminalToOwnLayer_surplus_spec τ hshape q N M d m hcopies T
  have he : 1-generatedComponentDeficit τ T.val.val.val.length (fun _=>0)
      (actualRaw τ (fun _=>0) T.val.val.val)=
        -((q : ℤ)+((centeredTerminalToOwnLayer τ q N M d m T).1 : ℤ)) := by omega
  rw [he] at hm
  exact hm

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.CenteredSupport

end

/-! ## `uncentered_energy_terminal_boxes` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanTerminalFamily
open GramRankOne InitialWrapHermite MPInverse SchurSourcePhysical
open MultiWalkSource.RawCleanUnitState
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance meanTerminalCopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
variable (τ : Copy J  →  FramedShape)
local notation "s0" => (fun _ : Copy J=>(0 : Fin 2))

noncomputable local instance terminalFintype (s : Copy J  →  Fin 2) (N M : ℕ) :
    Fintype (SourceClean.ResponseBoxes.BoundedSourceTerminal τ s N M) := Fintype.ofFinite _

/-- The uncentered terminal palette has no block-isolation indicator. -/
noncomputable def uncenteredPairedTerminalResponseFamily
    (p : Copy J  →  Polynomial ℝ) (M N : ℕ) (W : ℝ) : ℝ :=
  ∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s0 N M,
    CleanResponse.pairedSignedMass (d:=d) (m:=m) τ T.val.val*
      SourceClean.ResponseBoxes.terminalSourceResponseBox
        (d:=d) (m:=m) τ s0 T.val p M W

private theorem projected_heterogeneous_queries_zero
    (s : Copy J  →  Fin 2) (hs : s  ≠  s0) (a : J  →  Fin d)
    (c : Copy J  →  Fin d) :
    (∏i : Copy J,schurSourceProjectedRootWeight (CleanResponse.blockQueryKind a i) (s i) (c i))=0 := by
  have hi : ∃i : Copy J,s i  ≠  0 := by
    by_contra hn
    apply hs
    funext i
    by_contra h
    exact hn ⟨i,h⟩
  obtain ⟨i,hi⟩ := hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [CleanResponse.blockQueryKind,schurSourceProjectedRootWeight,ite_eq_right hi]

private theorem signedMass_heterogeneous_queries_zero
    (s : Copy J  →  Fin 2) (hs : s  ≠  s0) (a : J  →  Fin d)
    {N : ℕ} (X : SourceClean.State τ s N) :
    SourceClean.signedMass (m:=m) τ s X (CleanResponse.blockQueryKind a)=0 := by
  have hz (Y : SourceClean.Numeric τ s X d m) :
      SourceClean.rootWeight (m:=m) τ s X (CleanResponse.blockQueryKind a) Y=0 := by
    exact projected_heterogeneous_queries_zero s hs a
      (fun i=>Y.circle (Quotient.mk _ (.inr (.inr i))))
  by_cases hr : SourceClean.Reduced τ s X
  · simp only [SourceClean.signedMass,SourceClean.reducedLabelSum,ite_eq_left hr,hz,
      Finset.sum_const_zero,zero_mul]
  · simp only [SourceClean.signedMass,SourceClean.reducedLabelSum,ite_eq_right hr,
      Finset.sum_const_zero,zero_mul]

/-- Complete actual mean energy. Shared output queries are contracted
inside the SAME numerical terminal palette; inactive sectors have their
literal pointwise zero projected root weight. The ALL-run divisor occurs
once and the finite horizon is the genuine common profile horizon. -/
theorem integral_sourceEnergyBlocks_eq_terminal_response_boxes
    (hd : d  ≠  0) (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    (p : Copy J  →  Polynomial ℝ) (M : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,sourceEnergyBlock v τ p b ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card (Copy J)*M+1),
        uncenteredPairedTerminalResponseFamily (d:=d) (m:=m) τ p M n.val
          (2*SourceClean.orientedUnitMass d m)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  simp_rw [sourceEnergyBlocks_product_eq_queries]
  rw [integral_finsetSum]
  · have ha (a : J  →  Fin d) :
        (∫v : Fin m  →  Fin d  →  ℝ,∏i : Copy J,
          diagonalSchurSourcePolynomial v (p i) (CleanResponse.blockQueryKind a i) (τ i)
          ∂gaussianSample d m)=
        ∑s : Copy J  →  Fin 2,∑n : Fin (Fintype.card (Copy J)*M+1),
          (∑T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s n.val M,
            SourceClean.signedMass (m:=m) τ s T.val.val (CleanResponse.blockQueryKind a)*
              SourceClean.ResponseBoxes.terminalSourceResponseBox
                (d:=d) (m:=m) τ s T.val p M (2*SourceClean.orientedUnitMass d m))/
                  ((2^n.val*n.val.factorial : ℕ) : ℝ) :=
      SourceClean.ResponseBoxes.integral_sourcePolynomialProduct_eq_terminal_response_boxes
        (m:=m) τ hd hshape p M hp (CleanResponse.blockQueryKind a)
    change (∑a : J  →  Fin d,∫v : Fin m  →  Fin d  →  ℝ,∏i : Copy J,
      diagonalSchurSourcePolynomial v (p i) (CleanResponse.blockQueryKind a i) (τ i)
      ∂gaussianSample d m)=_
    simp_rw [ha]
    rw [Finset.sum_comm,Finset.sum_eq_single s0]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [←Finset.sum_div,Finset.sum_comm]
      congr 1
      unfold uncenteredPairedTerminalResponseFamily
      apply Finset.sum_congr rfl
      intro T hT
      rw [←Finset.sum_mul,←CleanResponse.pairedSignedMass_eq_sum_queries τ hd]
    · intro s hs hne
      have hz (a : J  →  Fin d) (N : ℕ)
          (T : SourceClean.ResponseBoxes.BoundedSourceTerminal τ s N M) :
          SourceClean.signedMass (m:=m) τ s T.val.val (CleanResponse.blockQueryKind a)=0 :=
        signedMass_heterogeneous_queries_zero τ s hne a T.val.val
      simp only [hz,zero_mul,Finset.sum_const_zero,zero_div]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ s0))
  · intro a ha
    exact (diagonalSchurSourcePolynomialProduct_isPolyFn hd τ p
      (fun i=>some (a i.1))).integrable

/-- Physical W=2mu=a_feature*gamma, with the ordinary source response
G*(XG)^l and no held ROOT shift. Equal sources at J=Fin1 give the actual
source-vector energy mean, including all original numerical coincidences. -/
theorem integral_sourceEnergyBlocks_eq_physical_terminal_response_boxes
    (hd : 0 < d) (hshape : ∀i,HorizontalSpaceSupport.ProperHorizontalShape (τ i))
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : Copy J  →  Polynomial ℝ) (M : ℕ) (hp : ∀i,(p i).natDegree  ≤  M) :
    (∫v : Fin m  →  Fin d  →  ℝ,∏b : J,sourceEnergyBlock v τ p b ∂gaussianSample d m)=
      ∑n : Fin (Fintype.card (Copy J)*M+1),
        uncenteredPairedTerminalResponseFamily (d:=d) (m:=m) τ p M n.val
          (gramFiniteFeatureScale d*γ)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have h := integral_sourceEnergyBlocks_eq_terminal_response_boxes (m:=m) τ hd.ne' hshape p M hp
  simpa only [SourceClean.source_two_orientedUnitMass_eq_physical hd hcal] using h

/-- The actual source-vector energy mean is the uncentered ONE-block
specialization. Both copies use the SAME original source and polynomial. -/
theorem integral_sourceVector_energy_eq_physical_terminal_response_boxes
    (hd : 0 < d) (τ0 : FramedShape) (hshape : HorizontalSpaceSupport.ProperHorizontalShape τ0)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (p : Polynomial ℝ) (M : ℕ) (hp : p.natDegree  ≤  M) :
    (∫v : Fin m  →  Fin d  →  ℝ,sourceVector v τ0 p ⬝ᵥ sourceVector v τ0 p ∂gaussianSample d m)=
      ∑n : Fin (2*M+1),
        uncenteredPairedTerminalResponseFamily (d:=d) (m:=m)
          (fun _ : Copy (Fin 1)=>τ0) (fun _=>p) M n.val
            (gramFiniteFeatureScale d*γ)/((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  have h := integral_sourceEnergyBlocks_eq_physical_terminal_response_boxes
    (J:=Fin 1) (fun _ : Copy (Fin 1)=>τ0) hd (fun _=>hshape) hcal (fun _=>p) M (fun _=>hp)
  have hcard : Fintype.card (Copy (Fin 1))=2 := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin,Nat.one_mul]
  let f : ℕ → ℝ := fun n =>
    uncenteredPairedTerminalResponseFamily (d:=d) (m:=m)
      (fun _ : Copy (Fin 1)=>τ0) (fun _=>p) M n
        (gramFiniteFeatureScale d*γ)/((2^n*n.factorial : ℕ) : ℝ)
  simp only [sourceEnergyBlock,Fin.prod_univ_one] at h
  change (∫v : Fin m → Fin d → ℝ,sourceVector v τ0 p ⬝ᵥ sourceVector v τ0 p
    ∂gaussianSample d m)=∑n : Fin (Fintype.card (Copy (Fin 1))*M+1),f n.val at h
  change (∫v : Fin m → Fin d → ℝ,sourceVector v τ0 p ⬝ᵥ sourceVector v τ0 p
    ∂gaussianSample d m)=∑n : Fin (2*M+1),f n.val
  rw [Fin.sum_univ_eq_sum_range f (Fintype.card (Copy (Fin 1))*M+1)] at h
  rw [Fin.sum_univ_eq_sum_range f (2*M+1)]
  simpa only [hcard] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanTerminalFamily

end
