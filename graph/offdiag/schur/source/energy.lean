import graph.offdiag.schur.source.polynomial_energy_probability
import graph.offdiag.schur.source.fixed_profile_inverse_bound
import graph.offdiag.schur.source.ordinary_source_budget

/-!
# Energy

This module collects the following parts, each in its own section:

- `energy_fixed_profile_inverse`
- `energy_all_profile_inverse`
- `energy_mean_profile_inverse`
- `energy_mean_all_profile_inverse`
-/

/-! ## `energy_fixed_profile_inverse` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Profile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource MultiWalkSource.RawCleanUnitState SourceClean
open SourceRecord SourceEnergy.DimensionMass
variable {J : Type} [Fintype J] {d m : ℕ}

/-- The genuine paired-palette inverse response on a SAME own-u terminal.
The whole-block centered Wick predicate is retained literally. -/
noncomputable def fixedTerminalEnergyTerm (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (u N d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) : ℝ :=
  let X:=T.val.val
  let P:=actualRaw τ (fun _=>0) X
  if Wick.isolatedCopies (Components.slotBlock τ X.length) P=∅ then
    pairedRootMass τ X.length P d m*
      fixedTerminalInverseResponseBox τ l (Fintype.card J) u N d m γ cutoff M T
  else 0

private theorem energyProfile80_copies : Fintype.card (Copy J)=2*Fintype.card J := by
  simp only [Copy,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem energyProfile80_weight_eq
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ) (γ a : ℝ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) :
    fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ a T=
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val))))/(Real.sqrt (a*γ))^(∑b : Copy J,l b) := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

/-- The terminal surplus is exactly the computed physical paired surplus.
It is not supplied as a deficit gain or an independently chosen parameter. -/
theorem fixedTerminal_pairedRootOwnSurplus_eq
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) :
    pairedRootOwnSurplus τ T.val.val.length (actualRaw τ (fun _=>0) T.val.val)=u := by
  change recordSurplus τ T.val.val.length (actualRaw τ (fun _=>0) T.val.val)
    (Fintype.card J)=u
  exact T.val.property.2.2.2.2

/-- The actual paired palette and the whole ordinary inverse response box
are bounded only AFTER their signs and all original labels are summed. -/
theorem fixedTerminalEnergyTerm_abs_le_weight
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u N d m : ℕ)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) :
    |fixedTerminalEnergyTerm τ l u N d m γ cutoff M T|  ≤ 
      ((2 : ℝ)^Fintype.card J*Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
        (gramFiniteFeatureScale d) T := by
  let X:=T.val.val
  let P:=actualRaw τ (fun _=>0) X
  let R:=Nat.card (Quotient (rowSetoid τ X.length (fun _=>0) P))
  let F:=∑b : Copy J,l b
  let r:=Real.sqrt (gramFiniteFeatureScale d*γ)
  let D:=Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))
  have hγ : 0  ≤  γ/2 := by linarith
  have hD : 0  ≤  D := Real.sqrt_nonneg _
  have hweight : 0  ≤  fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
      (gramFiniteFeatureScale d) T := by
    rw [energyProfile80_weight_eq]
    exact div_nonneg (pow_nonneg hγ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  unfold fixedTerminalEnergyTerm
  dsimp only
  split_ifs with hP
  · have hmass := pairedRootMass_abs_le_centered_own_sqrt τ X.length hshape P
      (by omega : 0 < d) hcal hP
    rw [fixedTerminal_pairedRootOwnSurplus_eq τ l u N d m T] at hmass
    have hbox := fixedTerminalInverseResponseBox_abs_le τ l (Fintype.card J) u N d m
      hd hm hcal hγ0 hγ1 cutoff M T
    have hN := terminalLayer_runs_le τ hshape (Fintype.card J) u N d m
      energyProfile80_copies T.val
    have h17 : (17 : ℝ)^N  ≤  (17 : ℝ)^terminalRunHorizon τ u :=
      pow_le_pow_right₀ (by norm_num) hN
    rw [abs_mul]
    calc
      _  ≤  (((2 : ℝ)^Fintype.card J*(γ/2)^R)*D)*
          (r⁻¹^F*((1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^N)) :=
        mul_le_mul hmass hbox (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hγ _)) hD)
      _ = ((2 : ℝ)^Fintype.card J*D*(1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^N)*
          fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
            (gramFiniteFeatureScale d) T := by
        rw [energyProfile80_weight_eq,inv_pow]
        dsimp only [R,F,r,D,X,P]
        ring
      _  ≤  _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h17 (by positivity)) hweight
  · rw [abs_zero]
    exact mul_nonneg (by positivity) hweight

/-- COMPLETE ALL-run-index bound at a fixed actual dirty-length profile.
The single 2^N N! normalization is canceled once by the genuine weighted
terminal count. There is no finite cutoff or number-of-runs factor. -/
theorem fixedTerminal_energy_inverse_response_normalized_sum_le
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) :
    letI : ∀N,Fintype (FixedTerminalLayer τ l (Fintype.card J) u N d m) :=
      fun N=>@Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l hshape (Fintype.card J) u N d m)
    (∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
        |fixedTerminalEnergyTerm τ l u N d m γ cutoff M T|)/runLabelNormalizer N)  ≤ 
      ((2 : ℝ)^Fintype.card J*Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      (compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l b)) := by
  let (N : ℕ) : Fintype (FixedTerminalLayer τ l (Fintype.card J) u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape (Fintype.card J) u N d m)
  let A := (2 : ℝ)^Fintype.card J*Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))*
    (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hf : 0 < gramFiniteFeatureScale d := gramFiniteFeatureScale_pos (by omega : 1 < d)
  have hc := fixedTerminalLayer_aspect_physical_normalized_sum_le τ l hshape
    (Fintype.card J) u d m D energyProfile80_copies γ (gramFiniteFeatureScale d) hγ0 hγ1 hf
  calc
    _  ≤  ∑N∈Finset.range (D+1),A*
        ((∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
          fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
            (gramFiniteFeatureScale d) T)/runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun T _=>fixedTerminalEnergyTerm_abs_le_weight
        τ l hshape u N d m hd hm hcal hγ0 hγ1 cutoff M T)
    _ = A*(∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
          fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
            (gramFiniteFeatureScale d) T)/runLabelNormalizer N) := by rw [Finset.mul_sum]
    _  ≤  A*((compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l b))) :=
      mul_le_mul_of_nonneg_left hc hA
    _ = _ := by dsimp only [A];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Profile

end

/-! ## `energy_all_profile_inverse` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Profile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource SourceRecord BoundedProfile
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyProfile80ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- The finite-feature correction is paid at a genuine OWN bounded length
profile, independently of every polynomial and clean-run cutoff. -/
theorem energy_profile_aspect_sqrt_le
    (τ : Copy J  →  FramedShape) (u d : ℕ) (hd : 2000  ≤  d)
    (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) :
    Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l.val b))  ≤ 
      (8 : ℝ)^(11*u)*(2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u) := by
  let S:=∑b : Copy J,(τ b).squares
  let j:=Fintype.card (Copy J)
  let B:=(8 : ℝ)^(11*u)*(2 : ℝ)^(S+j+u)
  have hf := sourceFiniteFeature_inverse_profile_le d S j u (∑b : Copy J,l.val b) hd
    (show (∑b : Copy J,l.val b)  ≤  8*S+9*j+212*u from l.property)
  have hfeature : gramFiniteFeatureScale d=1-1/(d : ℝ) := by
    unfold gramFiniteFeatureScale
    rw [one_div]
  have hx : (8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l.val b)  ≤  B := by
    rw [hfeature]
    calc
      _=(8 : ℝ)^(11*u)*(1/(1-1/(d : ℝ))^(∑b : Copy J,l.val b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  have h8 : (1 : ℝ)  ≤  (8 : ℝ)^(11*u) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ)  ≤  (2 : ℝ)^(S+j+u) := one_le_pow₀ (by norm_num)
  have hB : 1  ≤  B := by
    dsimp only [B]
    nlinarith [mul_nonneg (sub_nonneg.mpr h8) (sub_nonneg.mpr h2)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by change 0  ≤  B;linarith,?_⟩
  change (8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l.val b)  ≤  B^2
  exact hx.trans (by nlinarith)

/-- Quantitative ALL genuine dirty profiles and ALL clean-run indices.
The address and profile pools use the proved OWN horizon, and the actual
completion/aspect factor has already canceled at EACH profile. -/
theorem all_profiles_energy_inverse_response_normalized_sum_le
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) :
    letI : ∀(l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ),
        Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
      fun l N=>@Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
    (∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
      ∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u N d m,
          |fixedTerminalEnergyTerm τ l.val u N d m γ cutoff M T|)/runLabelNormalizer N)  ≤ 
      ((2 : ℝ)^Fintype.card J*Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J)*
      (terminalAddressPool τ u : ℝ)*(8 : ℝ)^(11*u)*
      (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u) := by
  let (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
  let A:=(2 : ℝ)^Fintype.card J*Real.sqrt ((d : ℝ)^(-((Fintype.card J+u : ℕ) : ℤ)))*
    (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u
  let B:=(8 : ℝ)^(11*u)*
    (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u)
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hB : 0  ≤  B := by dsimp only [B];positivity
  have hpool : 0  ≤  (terminalAddressPool τ u : ℝ) := Nat.cast_nonneg _
  have hcard : (Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)  ≤ 
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J) := by
    exact_mod_cast terminalLengthProfiles_card_le τ u
  calc
    _ ≤ ∑_l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
        A*(terminalAddressPool τ u : ℝ)*B := by
      apply Finset.sum_le_sum
      intro l hl
      apply (fixedTerminal_energy_inverse_response_normalized_sum_le
        τ l.val hshape u d m D hd hm hcal hγ0 hγ1 cutoff M).trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast compressedRecordPool_le_terminalAddressPool τ l.val hshape u l.property) hA)
        (energy_profile_aspect_sqrt_le τ u d hd l)
        (Real.sqrt_nonneg _) (mul_nonneg hA hpool)
    _=(Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)*
        (A*(terminalAddressPool τ u : ℝ)*B) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg hA hpool) hB)
      dsimp only [A,B] at h
      convert h using 1
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Profile

end

/-! ## `energy_mean_profile_inverse` -/

section

open Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanProfile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource MultiWalkSource.RawCleanUnitState SourceClean
open SourceRecord SourceEnergy.DimensionMass
variable {J : Type} [Fintype J] {d m : ℕ}

/-- The UNCENTERED paired-palette inverse response on a SAME own-u terminal.
This is the honest mean-energy branch; it has no block-isolation gate. -/
noncomputable def fixedTerminalMeanEnergyTerm (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (u N d m : ℕ) (γ : ℝ) (cutoff : Copy J  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) : ℝ :=
  let X:=T.val.val
  let P:=actualRaw τ (fun _=>0) X
  pairedRootMass τ X.length P d m*
    fixedTerminalInverseResponseBox τ l (Fintype.card J) u N d m γ cutoff M T

private theorem energyMeanProfile80_copies : Fintype.card (Copy J)=2*Fintype.card J := by
  simp only [Copy,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem energyMeanProfile80_weight_eq
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ) (u N d m : ℕ) (γ a : ℝ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) :
    fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ a T=
      (γ/2)^(Nat.card (Quotient (rowSetoid τ T.val.val.length (fun _=>0)
        (actualRaw τ (fun _=>0) T.val.val))))/(Real.sqrt (a*γ))^(∑b : Copy J,l b) := by
  rcases T with ⟨⟨X,hX⟩,hL⟩
  cases X with
  | mk k Q E hrows =>
    change k=l at hL
    cases hL
    rfl

/-- The actual uncentered palette and whole ordinary inverse box are
bounded after the full signed palette. At own u=0 its dimension gain is1. -/
theorem fixedTerminalMeanEnergyTerm_abs_le_weight
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u N d m : ℕ)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ)
    (T : FixedTerminalLayer τ l (Fintype.card J) u N d m) :
    |fixedTerminalMeanEnergyTerm τ l u N d m γ cutoff M T|  ≤ 
      ((2 : ℝ)^Fintype.card J*((d : ℝ)^(-(u : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
        (gramFiniteFeatureScale d) T := by
  let X:=T.val.val
  let P:=actualRaw τ (fun _=>0) X
  let R:=Nat.card (Quotient (rowSetoid τ X.length (fun _=>0) P))
  let F:=∑b : Copy J,l b
  let r:=Real.sqrt (gramFiniteFeatureScale d*γ)
  let D:=((d : ℝ)^(-(u : ℤ)))
  have hγ : 0  ≤  γ/2 := by linarith
  have hD : 0  ≤  D := zpow_nonneg (Nat.cast_nonneg d) _
  have hweight : 0  ≤  fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
      (gramFiniteFeatureScale d) T := by
    rw [energyMeanProfile80_weight_eq]
    exact div_nonneg (pow_nonneg hγ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  unfold fixedTerminalMeanEnergyTerm
  dsimp only
  have hmass := pairedRootMass_abs_le_uncentered_own_surplus τ X.length hshape P
    (by omega : 0 < d) hcal
  rw [Profile.fixedTerminal_pairedRootOwnSurplus_eq τ l u N d m T] at hmass
  have hbox := fixedTerminalInverseResponseBox_abs_le τ l (Fintype.card J) u N d m
    hd hm hcal hγ0 hγ1 cutoff M T
  have hN := terminalLayer_runs_le τ hshape (Fintype.card J) u N d m
    energyMeanProfile80_copies T.val
  have h17 : (17 : ℝ)^N  ≤  (17 : ℝ)^terminalRunHorizon τ u :=
    pow_le_pow_right₀ (by norm_num) hN
  rw [abs_mul]
  calc
    _  ≤  (((2 : ℝ)^Fintype.card J*(γ/2)^R)*D)*
        (r⁻¹^F*((1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^N)) :=
      mul_le_mul hmass hbox (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hγ _)) hD)
    _ = ((2 : ℝ)^Fintype.card J*D*(1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^N)*
        fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
          (gramFiniteFeatureScale d) T := by
      rw [energyMeanProfile80_weight_eq,inv_pow]
      dsimp only [R,F,r,D,X,P]
      ring
    _  ≤  _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h17 (by positivity)) hweight

/-- COMPLETE ALL-run-index bound at a fixed actual dirty-length profile.
The single 2^N N! normalization is canceled once by the genuine weighted
terminal count. There is no finite cutoff or number-of-runs factor. -/
theorem fixedTerminal_mean_energy_inverse_response_normalized_sum_le
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i)) (u d m D : ℕ)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) :
    letI : ∀N,Fintype (FixedTerminalLayer τ l (Fintype.card J) u N d m) :=
      fun N=>@Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l hshape (Fintype.card J) u N d m)
    (∑N∈Finset.range (D+1),
      (∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
        |fixedTerminalMeanEnergyTerm τ l u N d m γ cutoff M T|)/runLabelNormalizer N)  ≤ 
      ((2 : ℝ)^Fintype.card J*((d : ℝ)^(-(u : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      (compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l b)) := by
  let (N : ℕ) : Fintype (FixedTerminalLayer τ l (Fintype.card J) u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l hshape (Fintype.card J) u N d m)
  let A := (2 : ℝ)^Fintype.card J*((d : ℝ)^(-(u : ℤ)))*
    (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hf : 0 < gramFiniteFeatureScale d := gramFiniteFeatureScale_pos (by omega : 1 < d)
  have hc := fixedTerminalLayer_aspect_physical_normalized_sum_le τ l hshape
    (Fintype.card J) u d m D energyMeanProfile80_copies γ (gramFiniteFeatureScale d) hγ0 hγ1 hf
  calc
    _  ≤  ∑N∈Finset.range (D+1),A*
        ((∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
          fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
            (gramFiniteFeatureScale d) T)/runLabelNormalizer N) := by
      apply Finset.sum_le_sum
      intro N hN
      rw [←mul_div_assoc]
      apply (div_le_div_iff_of_pos_right (runLabelNormalizer_pos N)).mpr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun T _=>fixedTerminalMeanEnergyTerm_abs_le_weight
        τ l hshape u N d m hd hm hcal hγ0 hγ1 cutoff M T)
    _ = A*(∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l (Fintype.card J) u N d m,
          fixedTerminalAspectPhysicalWeight τ l (Fintype.card J) u N d m γ
            (gramFiniteFeatureScale d) T)/runLabelNormalizer N) := by rw [Finset.mul_sum]
    _  ≤  A*((compressedRecordPool τ l (386*u) : ℝ)*
        Real.sqrt ((8 : ℝ)^(11*u)/(gramFiniteFeatureScale d)^(∑b : Copy J,l b))) :=
      mul_le_mul_of_nonneg_left hc hA
    _ = _ := by dsimp only [A];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanProfile

end

/-! ## `energy_mean_all_profile_inverse` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanProfile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource SourceRecord SourceEnergy.Profile BoundedProfile
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance energyMeanProfile80ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- Honest UNCENTERED ALL-profile energy response bound. The dimension
factor is d^-u; no centered single-block improvement is asserted. -/
theorem all_profiles_mean_energy_inverse_response_normalized_sum_le
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) :
    letI : ∀(l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ),
        Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
      fun l N=>@Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
    (∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
      ∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u N d m,
          |fixedTerminalMeanEnergyTerm τ l.val u N d m γ cutoff M T|)/runLabelNormalizer N)  ≤ 
      ((2 : ℝ)^Fintype.card J*((d : ℝ)^(-(u : ℤ)))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J)*
      (terminalAddressPool τ u : ℝ)*(8 : ℝ)^(11*u)*
      (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u) := by
  let (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
  let A:=(2 : ℝ)^Fintype.card J*((d : ℝ)^(-(u : ℤ)))*
    (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u
  let B:=(8 : ℝ)^(11*u)*
    (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u)
  have hA : 0  ≤  A := by dsimp only [A];positivity
  have hB : 0  ≤  B := by dsimp only [B];positivity
  have hpool : 0  ≤  (terminalAddressPool τ u : ℝ) := Nat.cast_nonneg _
  have hcard : (Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)  ≤ 
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J) := by
    exact_mod_cast terminalLengthProfiles_card_le τ u
  calc
    _ ≤ ∑_l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
        A*(terminalAddressPool τ u : ℝ)*B := by
      apply Finset.sum_le_sum
      intro l hl
      apply (fixedTerminal_mean_energy_inverse_response_normalized_sum_le
        τ l.val hshape u d m D hd hm hcal hγ0 hγ1 cutoff M).trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast compressedRecordPool_le_terminalAddressPool τ l.val hshape u l.property) hA)
        (energy_profile_aspect_sqrt_le τ u d hd l)
        (Real.sqrt_nonneg _) (mul_nonneg hA hpool)
    _=(Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)*
        (A*(terminalAddressPool τ u : ℝ)*B) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg hA hpool) hB)
      dsimp only [A,B] at h
      convert h using 1
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanProfile

end
