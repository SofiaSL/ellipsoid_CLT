import graph.offdiag.schur.source.bounded_terminal
import graph.offdiag.schur.source.fourth_energy
import graph.offdiag.schur.source.supported_terminal_layer
import graph.offdiag.schur.source.uncentered_energy_terminal_boxes
import graph.offdiag.schur.source.fixed_profile_inverse_bound

/-!
# Ordinary terminal family sum

This module collects the following parts, each in its own section:

- `inverse_energy_moments`
- `ordinary_terminal_layer`
- `ordinary_terminal_fixed_sum`
- `ordinary_terminal_family_sum`
-/

/-! ## `inverse_energy_moments` -/

section

open MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.InverseMoments
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse
open SourceRecord SupportedTerminal
variable {J : Type} [Fintype J]

noncomputable local instance inverseMoments81CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _

/-- Proof-irrelevant finite dictionaries do not alter a fixed profile/run
sum. No family, weight, or cardinality hypothesis is supplied. -/
private theorem profile_run_sum_eq_instances {L : Type} {T : L  →  ℕ  →  Type}
    {fL gL : Fintype L} {fT gT : ∀l N,Fintype (T l N)}
    (f : ∀l N,T l N  →  ℝ) (D : ℕ) (a : ℕ  →  ℝ) :
    (∑l∈@Finset.univ L fL,∑N∈Finset.range (D+1),
      (∑t∈@Finset.univ (T l N) (fT l N),f l N t)/a N)=
    ∑l∈@Finset.univ L gL,∑N∈Finset.range (D+1),
      (∑t∈@Finset.univ (T l N) (gT l N),f l N t)/a N := by
  have hL : fL=gL := Subsingleton.elim _ _
  have hT : fT=gT := Subsingleton.elim _ _
  cases hL
  cases hT
  rfl

theorem ownProfileInverseMass_centered_four_eq
    (τ : Copy (Fin 4)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (γ : ℝ) (cutoff : Copy (Fin 4)  →  ℕ) (M : ℕ) :
    ownProfileInverseMass τ hshape u d m D γ cutoff M true=
      FourthScalar.actualFourthProfileMass τ hshape u d m D γ cutoff M := by
  unfold ownProfileInverseMass FourthScalar.actualFourthProfileMass
  simp only [layerInverseTerm]; 
    apply profile_run_sum_eq_instances

theorem ownProfileInverseMass_mean_one_eq
    (τ : Copy (Fin 1)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (γ : ℝ) (cutoff : Copy (Fin 1)  →  ℕ) (M : ℕ) :
    ownProfileInverseMass τ hshape u d m D γ cutoff M false=
      MeanScalar.actualMeanProfileMass τ hshape u d m D γ cutoff M := by
  unfold ownProfileInverseMass MeanScalar.actualMeanProfileMass
  simp only [layerInverseTerm,Bool.false_eq_true,ite_false]; 
    apply profile_run_sum_eq_instances

/-- Genuine polynomial degree support, the literal common run horizon,
and the SAME terminal own-u cap enter the full centered family. -/
theorem integral_centered_inverseEnergy_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M) :
    |∫v : Fin m  →  Fin d  →  ℝ,∏b : J,
      (sourceEnergyBlock v τ (fun i=>mpInversePolynomial γ (cutoff i)) b-
        ∫w : Fin m  →  Fin d  →  ℝ,
          sourceEnergyBlock w τ (fun i=>mpInversePolynomial γ (cutoff i)) b
          ∂gaussianSample d m) ∂gaussianSample d m|  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m (Fintype.card (Copy J)*M) γ cutoff M true := by
  have hp (i : Copy J) : (mpInversePolynomial γ (cutoff i)).natDegree  ≤  M :=
    (mpInversePolynomial_natDegree_le γ (cutoff i)).trans (hcutoff i)
  have he := TerminalFamily.integral_centered_sourceEnergyBlocks_eq_physical_terminal_response_boxes
    (m:=m) τ hd hshape hcal (fun i=>mpInversePolynomial γ (cutoff i)) M hp
  rw [he]
  exact centered_terminal_response_family_abs_le_own_profiles (d:=d) (m:=m)
    τ hd.ne' hshape (Fintype.card (Copy J)*M) M γ cutoff

/-- Honest uncentered paired-root mean family, including zero path lengths. -/
theorem integral_mean_inverseEnergy_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M) :
    |∫v : Fin m  →  Fin d  →  ℝ,
      ∏b : J,sourceEnergyBlock v τ (fun i=>mpInversePolynomial γ (cutoff i)) b
      ∂gaussianSample d m|  ≤ 
      ∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m (Fintype.card (Copy J)*M) γ cutoff M false := by
  have hp (i : Copy J) : (mpInversePolynomial γ (cutoff i)).natDegree  ≤  M :=
    (mpInversePolynomial_natDegree_le γ (cutoff i)).trans (hcutoff i)
  have he := MeanTerminalFamily.integral_sourceEnergyBlocks_eq_physical_terminal_response_boxes
    (m:=m) τ hd hshape hcal (fun i=>mpInversePolynomial γ (cutoff i)) M hp
  rw [he]
  exact mean_terminal_response_family_abs_le_own_profiles (d:=d) (m:=m)
    τ hd.ne' hshape (Fintype.card (Copy J)*M) M γ cutoff

/-- Four centered ENERGY BLOCKS are eight literal original source copies.
The whole-BLOCK survivor is inside the actual family, not a premise. -/
theorem integral_mixed_centered_four_inverseEnergy_abs_le
    (τ : Copy (Fin 4)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv d m : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 4)  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M)
    (hroom : FourthScalar.ratio (∑i : Copy (Fin 4),(τ i).squares)
      (boundedTerminalOwnSurplusCap τ M) d  ≤  1/2) :
    |∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin 4,
      (sourceEnergyBlock v τ (fun i=>mpInversePolynomial γ (cutoff i)) b-
        ∫w : Fin m  →  Fin d  →  ℝ,
          sourceEnergyBlock w τ (fun i=>mpInversePolynomial γ (cutoff i)) b
          ∂gaussianSample d m) ∂gaussianSample d m|  ≤ 
      (d : ℝ)^(-2 : ℤ)*(FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^8 := by
  apply (integral_centered_inverseEnergy_abs_le_own_profiles τ hshape d m
    (by omega : 0 < d) hcal cutoff M hcutoff).trans
  calc
    _=∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        FourthScalar.actualFourthProfileMass τ hshape u.val d m
          (Fintype.card (Copy (Fin 4))*M) γ cutoff M :=
      Finset.sum_congr rfl (fun u _=>ownProfileInverseMass_centered_four_eq
        τ hshape u.val d m (Fintype.card (Copy (Fin 4))*M) γ cutoff M)
    _ ≤ _ := FourthScalar.actualFourthProfileMass_finite_sum_le_original_source_budget
      τ hshape Dv (boundedTerminalOwnSurplusCap τ M) d m
        (Fintype.card (Copy (Fin 4))*M) hDv hd hm hcal hγ0 hγ1 cutoff M hroom

/-- The mean uses its true TWO-source alphabet and dimension factor.
Only the final scalar radius is enlarged to the common C4 constant. -/
theorem integral_mixed_mean_inverseEnergy_abs_le
    (τ : Copy (Fin 1)  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv d m : ℕ) (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy (Fin 1)  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M)
    (hroom : MeanScalar.ratio (∑i : Copy (Fin 1),(τ i).squares)
      (boundedTerminalOwnSurplusCap τ M) d  ≤  1/2) :
    |∫v : Fin m  →  Fin d  →  ℝ,
      ∏b : Fin 1,sourceEnergyBlock v τ (fun i=>mpInversePolynomial γ (cutoff i)) b
      ∂gaussianSample d m|  ≤ 
      (FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
  apply (integral_mean_inverseEnergy_abs_le_own_profiles τ hshape d m
    (by omega : 0 < d) hcal cutoff M hcutoff).trans
  calc
    _=∑u : Fin (boundedTerminalOwnSurplusCap τ M+1),
        MeanScalar.actualMeanProfileMass τ hshape u.val d m
          (Fintype.card (Copy (Fin 1))*M) γ cutoff M :=
      Finset.sum_congr rfl (fun u _=>ownProfileInverseMass_mean_one_eq
        τ hshape u.val d m (Fintype.card (Copy (Fin 1))*M) γ cutoff M)
    _ ≤ (MeanScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 :=
      MeanScalar.actualMeanProfileMass_finite_sum_le_original_source_budget
        τ hshape Dv (boundedTerminalOwnSurplusCap τ M) d m
          (Fintype.card (Copy (Fin 1))*M) hDv hd hm hcal hγ0 hγ1 cutoff M hroom
    _ ≤ _ := by
      have hR : MeanScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2  ≤ 
          FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right MeanScalar.sourceRadiusConstant_le_fourth (by positivity))
          (sq_nonneg (Dv : ℝ))
      exact pow_le_pow_left₀ (by unfold MeanScalar.sourceRadiusConstant;positivity) hR 2

/-- Equal original sources give the actual source-vector dot-square mean.
This does not use the centered one-block identity. -/
theorem integral_sourceVector_inverseEnergy_le
    (τ0 : FramedShape) (hshape : ProperHorizontalShape τ0) (Dv d m : ℕ)
    (hDv : τ0.toShape.vertexCount  ≤  Dv) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff M : ℕ) (hcutoff : cutoff  ≤  M)
    (hroom : MeanScalar.ratio (∑_i : Copy (Fin 1),τ0.squares)
      (boundedTerminalOwnSurplusCap (fun _ : Copy (Fin 1)=>τ0) M) d  ≤  1/2) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      sourceVector v τ0 (mpInversePolynomial γ cutoff) ⬝ᵥ
        sourceVector v τ0 (mpInversePolynomial γ cutoff) ∂gaussianSample d m)  ≤ 
      (FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
  have h := integral_mixed_mean_inverseEnergy_abs_le (fun _ : Copy (Fin 1)=>τ0)
    (fun _=>hshape) Dv d m (fun _=>hDv) hd hm hcal hγ0 hγ1 (fun _=>cutoff) M
      (fun _=>hcutoff) hroom
  have hh : |∫v : Fin m  →  Fin d  →  ℝ,
      sourceVector v τ0 (mpInversePolynomial γ cutoff) ⬝ᵥ
        sourceVector v τ0 (mpInversePolynomial γ cutoff) ∂gaussianSample d m|  ≤ 
      (FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
    simpa only [sourceEnergyBlock,Fin.prod_univ_one] using h
  exact (le_abs_self _).trans hh

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.InverseMoments

end

/-! ## `ordinary_terminal_layer` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile SourceEnergy
open MultiWalkSource.RawCleanUnitState SourceRecord SourceClean.CenteredSupport
variable {J : Type} [Fintype J] {N M d m : ℕ}

noncomputable local instance ordinary82CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _

/-- The support-independent cap is computed on the final ordinary terminal. -/
noncomputable abbrev ordinaryTerminalOwnSurplusCap (τ : Copy J  →  FramedShape) (M : ℕ) : ℕ :=
  SourceEnergy.SupportedTerminal.boundedTerminalOwnSurplusCap τ M

noncomputable def ordinaryTerminalState (τ : Copy J  →  FramedShape)
    (T : BoundedCenteredTerminal τ N M d m) : SourceClean.State τ (fun _ => 0) N :=
  T.val.val.val

noncomputable def ordinaryTerminalOwnSurplus (τ : Copy J  →  FramedShape)
    (T : BoundedCenteredTerminal τ N M d m) : ℕ :=
  recordSurplus τ (ordinaryTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _ => 0) (ordinaryTerminalState τ T)) (Fintype.card J)

/-- The actual common-query support already supplies the same numerical
palette, both selectors and the no-single-root-component condition. -/
noncomputable def ordinaryTerminalLayer (τ : Copy J  →  FramedShape)
    (T : BoundedCenteredTerminal τ N M d m) :
    TerminalLayer τ (Fintype.card J) (ordinaryTerminalOwnSurplus τ T) N d m :=
  ⟨ordinaryTerminalState τ T,T.val.val.property,
    T.property.1,T.property.2.1,T.property.2.2,rfl⟩

theorem ordinaryTerminalLayer_state (τ : Copy J  →  FramedShape)
    (T : BoundedCenteredTerminal τ N M d m) :
    (ordinaryTerminalLayer τ T).val = ordinaryTerminalState τ T := rfl

/-- The raw cap uses no paired-query mass or nonzero-palette hypothesis. -/
theorem ordinaryTerminalOwnSurplus_le_cap (τ : Copy J  →  FramedShape)
    (T : BoundedCenteredTerminal τ N M d m) :
    ordinaryTerminalOwnSurplus τ T  ≤  ordinaryTerminalOwnSurplusCap τ M := by
  change SourceEnergy.DimensionMass.pairedRootOwnSurplus τ
    (ordinaryTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _ => 0) (ordinaryTerminalState τ T))  ≤  _
  exact SourceEnergy.DimensionMass.pairedRootOwnSurplus_le_at_length_cap τ
    (ordinaryTerminalState τ T).length
    (SourceClean.actualRaw τ (fun _ => 0) (ordinaryTerminalState τ T)) M T.val.property

/-- Only the support-independent finite code TYPE from current81 is reused.
Its decoder retains the identical State and fixed run index. -/
noncomputable def ordinaryTerminalCode (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : BoundedCenteredTerminal τ N M d m) :
    SourceEnergy.SupportedTerminal.TerminalLayerCode τ
      (ordinaryTerminalOwnSurplusCap τ M) N d m := by
  let u : Fin (ordinaryTerminalOwnSurplusCap τ M+1) :=
    ⟨ordinaryTerminalOwnSurplus τ T,Nat.lt_succ_iff.mpr (ordinaryTerminalOwnSurplus_le_cap τ T)⟩
  let t : TerminalLayer τ (Fintype.card J) u.val N d m := ordinaryTerminalLayer τ T
  have hc : Fintype.card (Copy J) = 2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  exact ⟨u,⟨⟨t.val.length,terminalLayer_length_le τ hshape (Fintype.card J)
    u.val N d m hc t⟩,⟨t,rfl⟩⟩⟩

theorem ordinaryTerminalCode_state (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : BoundedCenteredTerminal τ N M d m) :
    SourceEnergy.SupportedTerminal.terminalLayerCodeState τ (ordinaryTerminalCode τ hshape T) =
      ordinaryTerminalState τ T := rfl

theorem ordinaryTerminalCode_surplus (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : BoundedCenteredTerminal τ N M d m) :
    (ordinaryTerminalCode τ hshape T).1.val = ordinaryTerminalOwnSurplus τ T := rfl

theorem ordinaryTerminalCode_profile (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (T : BoundedCenteredTerminal τ N M d m) :
    (ordinaryTerminalCode τ hshape T).2.1.val = (ordinaryTerminalState τ T).length := rfl

/-- The code remembers every original terminal datum. No query, run,
profile, cutoff or surplus multiplicity is inserted. -/
theorem ordinaryTerminalCode_injective (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) :
    Function.Injective (ordinaryTerminalCode (N:=N) (M:=M) (d:=d) (m:=m) τ hshape) := by
  intro T U h
  have hs := congrArg (SourceEnergy.SupportedTerminal.terminalLayerCodeState τ) h
  change ordinaryTerminalState τ T = ordinaryTerminalState τ U at hs
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact hs

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport

end

/-! ## `ordinary_terminal_fixed_sum` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse SourceEnergy
open SourceRecord SourceClean.ResponseBoxes SourceClean.CenteredSupport
variable {J : Type} [Fintype J] {N M d m : ℕ}

noncomputable local instance ordinaryFixed82CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
noncomputable local instance ordinaryFixed82TerminalFintype (τ : Copy J  →  FramedShape) (N M d m : ℕ) :
    Fintype (BoundedCenteredTerminal τ N M d m) := Fintype.ofFinite _
noncomputable local instance ordinaryFixed82ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- The complete ordinary palette at the one common query a multiplies
its full signed ordinary-polynomial clean response box. -/
noncomputable def boundedOrdinaryInverseTerm (τ : Copy J  →  FramedShape)
    (N M d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d)
    (T : BoundedCenteredTerminal τ N M d m) : ℝ :=
  SourceClean.signedMass (m:=m) τ (fun _ => 0) T.val.val.val (fun _ => some a)*
    terminalSourceResponseBox (d:=d) (m:=m) τ (fun _ => 0) T.val.val
      (fun i => mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ)

/-- State equality identifies the actual ordinary palette and the marked
zero-unit terminal; all other subtype fields are proofs. -/
theorem fixedTerminalInverseResponseTerm_eq_bounded_of_state
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ)
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m)
    (B : BoundedCenteredTerminal τ N M d m) (hstate : T.val.val = B.val.val.val) :
    fixedTerminalInverseResponseTerm τ l (Fintype.card J) u N d m γ cutoff M a T =
      boundedOrdinaryInverseTerm τ N M d m γ cutoff a B := by
  have hb := SourceEnergy.SupportedTerminal.fixedTerminalInverseResponseBox_eq_of_state
    τ l u N d m γ cutoff M T B.val hstate
  unfold fixedTerminalInverseResponseTerm boundedOrdinaryInverseTerm
  rw [hb,hstate]

noncomputable def ordinaryTerminalCodeInverseTerm (τ : Copy J  →  FramedShape)
    (E N d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d)
    (Z : SourceEnergy.SupportedTerminal.TerminalLayerCode τ E N d m) : ℝ :=
  fixedTerminalInverseResponseTerm τ Z.2.1.val (Fintype.card J) Z.1.val N d m
    γ cutoff M a Z.2.2

theorem ordinaryTerminalCodeInverseTerm_eq
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d)
    (T : BoundedCenteredTerminal τ N M d m) :
    ordinaryTerminalCodeInverseTerm τ (ordinaryTerminalOwnSurplusCap τ M) N d m γ cutoff M a
        (ordinaryTerminalCode τ hshape T) = boundedOrdinaryInverseTerm τ N M d m γ cutoff a T := by
  apply fixedTerminalInverseResponseTerm_eq_bounded_of_state
  exact ordinaryTerminalCode_state τ hshape T

/-- FIXED-N finite-image enlargement. The target is the SAME own-u,
profile and State layer; every summand is the actual ordinary fixed term. -/
theorem sum_boundedOrdinaryInverseTerm_abs_le_layers
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d) :
    letI : ∀(u : Fin (ordinaryTerminalOwnSurplusCap τ M+1))
        (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)),
        Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
      fun u l => @Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m)
    (∑T : BoundedCenteredTerminal τ N M d m,
      |boundedOrdinaryInverseTerm τ N M d m γ cutoff a T|)  ≤ 
      ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u.val N d m γ cutoff M a T| := by
  let (u : Fin (ordinaryTerminalOwnSurplusCap τ M+1))
      (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m)
  let enc := ordinaryTerminalCode (N:=N) (M:=M) (d:=d) (m:=m) τ hshape
  let g : SourceEnergy.SupportedTerminal.TerminalLayerCode τ
      (ordinaryTerminalOwnSurplusCap τ M) N d m  →  ℝ :=
    fun Z => |ordinaryTerminalCodeInverseTerm τ (ordinaryTerminalOwnSurplusCap τ M) N d m
      γ cutoff M a Z|
  calc
    _ = ∑T : BoundedCenteredTerminal τ N M d m,g (enc T) := by
      apply Finset.sum_congr rfl
      intro T hT
      exact congrArg abs (ordinaryTerminalCodeInverseTerm_eq τ hshape γ cutoff a T).symm
    _ = ∑Z∈Finset.univ.image enc,g Z :=
      (Finset.sum_image (fun T _ U _ h => ordinaryTerminalCode_injective τ hshape h)).symm
    _  ≤  ∑Z,g Z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun Z _ _ => abs_nonneg _)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Fintype.sum_sigma]
      rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport

end

/-! ## `ordinary_terminal_family_sum` -/

section

open MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport
open InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport BoundedProfile MPInverse SourceEnergy
open SourceRecord SourceClean.ResponseBoxes SourceClean.CenteredSupport
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance ordinaryFamily82CopyDecidableEq : DecidableEq (Copy J) := Classical.decEq _
noncomputable local instance ordinaryFamily82TerminalFintype (τ : Copy J  →  FramedShape) (N M d m : ℕ) :
    Fintype (BoundedCenteredTerminal τ N M d m) := Fintype.ofFinite _
noncomputable local instance ordinaryFamily82ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- The complete ordinary common-query family; no energy-pair coefficient
or BLOCK-survivor gate is substituted for its actual signed palette. -/
noncomputable def boundedOrdinaryInverseFamily (τ : Copy J  →  FramedShape)
    (N M d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d) : ℝ :=
  ∑T : BoundedCenteredTerminal τ N M d m,
    boundedOrdinaryInverseTerm τ N M d m γ cutoff a T

/-- One computed OWN-u layer, with the actual ordinary fixed term and
one run-label normalizer. No cutoff or query multiplicity is inserted. -/
noncomputable def ownProfileInverseMass (τ : Copy J  →  FramedShape)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ) (γ : ℝ)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d) : ℝ :=
  letI : ∀(l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ),
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
    fun l N => @Fintype.ofFinite _
      (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
  ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
    ∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u N d m,
        |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u N d m γ cutoff M a T|)/
          runLabelNormalizer N

/-- Sum the fixed-N images before finite Fubini. The positive divisor
always belongs to that same N; there is no count of possible run indices. -/
theorem normalized_boundedOrdinary_abs_sum_le_own_profiles
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d) :
    (∑N∈Finset.range (D+1),
      (∑T : BoundedCenteredTerminal τ N M d m,
        |boundedOrdinaryInverseTerm τ N M d m γ cutoff a T|)/runLabelNormalizer N)  ≤ 
      ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M a := by
  let (u : Fin (ordinaryTerminalOwnSurplusCap τ M+1))
      (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val)) (N : ℕ) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u.val N d m)
  have hdiv (N : ℕ) :
      (∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u.val N d m γ cutoff M a T|)/
              runLabelNormalizer N =
      ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
            |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u.val N d m γ cutoff M a T|)/
              runLabelNormalizer N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_div]
  calc
    _  ≤  ∑N∈Finset.range (D+1),
        (∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
          ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
            ∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
              |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u.val N d m γ cutoff M a T|)/
                runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro N hN
      exact (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
        (sum_boundedOrdinaryInverseTerm_abs_le_layers (N:=N) (M:=M) τ hshape γ cutoff a)
    _ = ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u.val),
          ∑N∈Finset.range (D+1),
            (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u.val N d m,
              |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u.val N d m γ cutoff M a T|)/
                runLabelNormalizer N := by
      simp_rw [hdiv]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rfl

/-- Absolute values follow each complete signed palette and ordinary box,
then the original signed run sum. The actual profile factor stays local. -/
theorem boundedOrdinaryInverseFamily_normalized_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (D M : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (a : Fin d) :
    |∑n : Fin (D+1),boundedOrdinaryInverseFamily τ n.val M d m γ cutoff a/
      runLabelNormalizer n.val|  ≤ 
      ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m D γ cutoff M a := by
  let f : ℕ  →  ℝ := fun N => boundedOrdinaryInverseFamily τ N M d m γ cutoff a/
    runLabelNormalizer N
  change |∑n : Fin (D+1),f n.val|  ≤  _
  rw [Fin.sum_univ_eq_sum_range f (D+1)]
  calc
    _  ≤  ∑N∈Finset.range (D+1),|f N| := Finset.abs_sum_le_sum_abs _ _
    _  ≤  ∑N∈Finset.range (D+1),
        (∑T : BoundedCenteredTerminal τ N M d m,
          |boundedOrdinaryInverseTerm τ N M d m γ cutoff a T|)/runLabelNormalizer N := by
      apply Finset.sum_le_sum
      intro N hN
      dsimp only [f]
      rw [abs_div,abs_of_pos (runLabelNormalizer_pos N)]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      unfold boundedOrdinaryInverseFamily
      exact Finset.abs_sum_le_sum_abs _ _
    _  ≤  _ := normalized_boundedOrdinary_abs_sum_le_own_profiles τ hshape D M γ cutoff a

/-- Proof-irrelevant enumerations preserve the same fixed terminal sum. -/
private theorem ordinary_sum_eq_instances {A : Type} {fA gA : Fintype A} (f : A → ℝ) :
    (∑x∈@Finset.univ A fA,f x) = ∑x∈@Finset.univ A gA,f x := by
  have hA : fA = gA := Subsingleton.elim _ _
  cases hA
  rfl

/-- The genuine common-a Gaussian product, actual inverse polynomial
degree support and the literal finite run horizon. This is an ordinary
coordinate moment, without an energy-pair or stochastic centering change. -/
theorem integral_inverseCoordinateProduct_abs_le_own_profiles
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (d m : ℕ) (hd : 0 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M) (a : Fin d) :
    |∫v : Fin m  →  Fin d  →  ℝ,
      (∏i : Copy J,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff i))
        (some a) (τ i)) ∂gaussianSample d m|  ≤ 
      ∑u : Fin (ordinaryTerminalOwnSurplusCap τ M+1),
        ownProfileInverseMass τ hshape u.val d m (Fintype.card (Copy J)*M) γ cutoff M a := by
  have hp (i : Copy J) : (mpInversePolynomial γ (cutoff i)).natDegree  ≤  M :=
    (mpInversePolynomial_natDegree_le γ (cutoff i)).trans (hcutoff i)
  have he := integral_traceFreeSourcePolynomialProduct_eq_physical_centered_terminal_boxes
    (m:=m) τ hd hshape hcal (fun i => mpInversePolynomial γ (cutoff i)) M hp a
  have he' :
      (∫v : Fin m  →  Fin d  →  ℝ,
        (∏i : Copy J,diagonalSchurSourcePolynomial v (mpInversePolynomial γ (cutoff i))
          (some a) (τ i)) ∂gaussianSample d m) =
        ∑n : Fin (Fintype.card (Copy J)*M+1),
          boundedOrdinaryInverseFamily τ n.val M d m γ cutoff a/runLabelNormalizer n.val := by
    apply he.trans
    unfold boundedOrdinaryInverseFamily boundedOrdinaryInverseTerm runLabelNormalizer
    apply Finset.sum_congr rfl
    intro n hn
    apply congrArg (fun t : ℝ => t/((2^n.val*n.val.factorial : ℕ) : ℝ))
    exact ordinary_sum_eq_instances
      (fun T : BoundedCenteredTerminal τ n.val M d m =>
        SourceClean.signedMass (m:=m) τ (fun _ => 0) T.val.val.val (fun _ => some a)*
          terminalSourceResponseBox (d:=d) (m:=m) τ (fun _ => 0) T.val.val
            (fun i => mpInversePolynomial γ (cutoff i)) M (gramFiniteFeatureScale d*γ))
  rw [he']
  exact boundedOrdinaryInverseFamily_normalized_abs_le_own_profiles
    τ hshape (Fintype.card (Copy J)*M) M γ cutoff a

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.TerminalSupport

end
