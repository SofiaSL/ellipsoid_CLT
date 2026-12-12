import graph.offdiag.schur.source.ordinary_terminal_family_sum
import graph.offdiag.schur.source.energy
import graph.offdiag.schur.source.ordinary_source_budget
import graph.offdiag.schur.source.energy_component_adapter
import graph.horizontal.source

/-!
# Coordinate

This module collects the following parts, each in its own section:

- `coordinate_all_profile_inverse`
- `coordinate_original_moments`
-/

/-! ## `coordinate_all_profile_inverse` -/

section

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Profile
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
open MultiWalkSource SourceRecord SourceEnergy SourceEnergy.Profile BoundedProfile
open SourceCoordinate.TerminalSupport
variable {J : Type} [Fintype J] {d m : ℕ}

noncomputable local instance coordinateProfile82ProfilesFintype (B : ℕ) :
    Fintype (BoundedNatProfile (Copy J) B) := Fintype.ofFinite _

/-- The genuine ordinary common-coordinate family retains its full
d^(-q-u) payment. Every profile and clean-run index is summed once. -/
theorem all_profiles_inverseCoordinate_response_normalized_sum_le
    (τ : Copy J   →   FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000   ≤   d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4   ≤   γ) (hγ1 : γ   ≤   3/4)
    (cutoff : Copy J   →   ℕ) (M : ℕ) (a : Fin d) :
    letI : ∀(l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ),
        Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
      fun l N=>@Fintype.ofFinite _
        (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
    (∑l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
      ∑N∈Finset.range (D+1),
        (∑T : FixedTerminalLayer τ l.val (Fintype.card J) u N d m,
          |fixedTerminalInverseResponseTerm τ l.val (Fintype.card J) u N d m γ cutoff M a T|)/runLabelNormalizer N)   ≤  
      (((d : ℝ)^(-((Fintype.card J : ℤ)+(u : ℤ))))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J)*
      (terminalAddressPool τ u : ℝ)*(8 : ℝ)^(11*u)*
      (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u) := by
  let (l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) (N : ℕ) :
      Fintype (FixedTerminalLayer τ l.val (Fintype.card J) u N d m) :=
    @Fintype.ofFinite _ (fixedTerminalLayer_finite τ l.val hshape (Fintype.card J) u N d m)
  let A:=((d : ℝ)^(-((Fintype.card J : ℤ)+(u : ℤ))))*
    (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u
  let B:=(8 : ℝ)^(11*u)*
    (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u)
  have hA : 0   ≤   A := by dsimp only [A];positivity
  have hB : 0   ≤   B := by dsimp only [B];positivity
  have hpool : 0   ≤   (terminalAddressPool τ u : ℝ) := Nat.cast_nonneg _
  have hcard : (Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)   ≤  
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J) := by
    exact_mod_cast terminalLengthProfiles_card_le τ u
  calc
    _  ≤  ∑_l : BoundedNatProfile (Copy J) (terminalLengthHorizon τ u),
        A*(terminalAddressPool τ u : ℝ)*B := by
      apply Finset.sum_le_sum
      intro l hl
      have hc : Fintype.card (Copy J)=2*Fintype.card J := by
        simp only [Copy,Fintype.card_prod,Fintype.card_fin]
        omega
      apply (fixedTerminal_inverse_response_normalized_sum_le
        τ l.val hshape (Fintype.card J) u d m D hc hd hm hcal hγ0 hγ1 cutoff M a).trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (by exact_mod_cast compressedRecordPool_le_terminalAddressPool τ l.val hshape u l.property) hA)
        (energy_profile_aspect_sqrt_le τ u d hd l)
        (Real.sqrt_nonneg _) (mul_nonneg hA hpool)
    _=(Nat.card (BoundedNatProfile (Copy J) (terminalLengthHorizon τ u)) : ℝ)*
        (A*(terminalAddressPool τ u : ℝ)*B) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _  ≤  _ := by
      have h := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (mul_nonneg hA hpool) hB)
      dsimp only [A,B] at h
      convert h using 1; ring

/-- The exact ordinary profile mass from the same finite terminal
reindexing is bounded without a profile or run multiplicity. -/
theorem ownProfileInverseMass_le_scalar_formula
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d) :
    ownProfileInverseMass τ hshape u d m D γ cutoff M a  ≤ 
      (((d : ℝ)^(-((Fintype.card J : ℤ)+(u : ℤ))))*
        (1922 : ℝ)^Fintype.card (Copy J)*(17 : ℝ)^terminalRunHorizon τ u)*
      ((Fintype.card (Copy J)+terminalLengthHorizon τ u : ℕ) : ℝ)^Fintype.card (Copy J)*
      (terminalAddressPool τ u : ℝ)*(8 : ℝ)^(11*u)*
      (2 : ℝ)^((∑b : Copy J,(τ b).squares)+Fintype.card (Copy J)+u) := by
  simpa only [ownProfileInverseMass] using
    all_profiles_inverseCoordinate_response_normalized_sum_le
      τ hshape u d m D hd hm hcal hγ0 hγ1 cutoff M a

/-- Every factor is the actual all-profile ordinary scalar envelope. -/
theorem ownProfileInverseMass_le_envelope
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (u d m D : ℕ) (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d) :
    ownProfileInverseMass τ hshape u d m D γ cutoff M a  ≤ 
      Scalar.envelope (∑i : Copy J,(τ i).squares) (Fintype.card (Copy J))
        (Fintype.card J) u d := by
  let S := ∑i : Copy J,(τ i).squares
  let j := Fintype.card (Copy J)
  have hnat : Nat.card (Copy J)=j := by
    dsimp only [j]
    exact Nat.card_eq_fintype_card
  have hlen : terminalLengthHorizon τ u=8*S+9*j+212*u := rfl
  have hprof : Fintype.card (Copy J)+terminalLengthHorizon τ u=Scalar.profilePool S j u := by
    rw [hlen]
    change j+(8*S+9*j+212*u)=8*S+10*j+212*u
    omega
  have hrun : terminalRunHorizon τ u=2*S+3*j+53*u := rfl
  have hrow : terminalRowHorizon τ u=Scalar.rowPool S j u := by
    unfold terminalRowHorizon
    rw [hlen]
    change S+(8*S+9*j+212*u)+j=9*S+10*j+212*u
    omega
  have hbase : 1+(4*S+2*j)*256=1024*S+512*j+1 := by omega
  have haddr : terminalAddressPool τ u=
      (Scalar.rowPool S j u+1)^(386*u)*(4*Scalar.rowPool S j u+1)^(1544*u)*
        (1024*S+512*j+1)^j := by
    unfold terminalAddressPool
    rw [hrow,hnat]
    change (Scalar.rowPool S j u+1)^(386*u)*(4*Scalar.rowPool S j u+1)^(1544*u)*
      (1+(4*S+2*j)*256)^j=_
    rw [hbase]
  have h := ownProfileInverseMass_le_scalar_formula
    τ hshape u d m D hd hm hcal hγ0 hγ1 cutoff M a
  rw [hprof,hrun,haddr] at h
  convert h using 1; 
    dsimp only [Scalar.envelope,Scalar.profilePool,Scalar.rowPool,S,j]; 
    push_cast; ring

/-- The finite actual ordinary family is funded by the ORIGINAL proper
source budget, after the unique normalization and all-profile summation. -/
theorem ownProfileInverseMass_finite_sum_le_original_source_budget
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv E d m D : ℕ) (hq : 0 < Fintype.card J)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (a : Fin d)
    (hroom : Scalar.ratio (∑i : Copy J,(τ i).squares)
      (Fintype.card (Copy J)) E d  ≤  1/2) :
    (∑u : Fin (E+1),ownProfileInverseMass τ hshape u.val d m D γ cutoff M a)  ≤ 
      (d : ℝ)^(-((Fintype.card J : ℕ) : ℤ))*
        (Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
          ((Fintype.card J*Dv : ℕ) : ℝ)^2)^(2*Fintype.card J) := by
  have hc : Fintype.card (Copy J)=2*Fintype.card J := by
    simp only [Copy,Fintype.card_prod,Fintype.card_fin]
    omega
  calc
    _  ≤  ∑u : Fin (E+1),Scalar.envelope (∑i : Copy J,(τ i).squares)
        (Fintype.card (Copy J)) (Fintype.card J) u.val d :=
      Finset.sum_le_sum (fun u _=>ownProfileInverseMass_le_envelope
        τ hshape u.val d m D hd hm hcal hγ0 hγ1 cutoff M a)
    _  ≤  _ := Scalar.actual_even_source_finite_envelope_bound
      (Fintype.card J) hq τ hshape Dv E d hc hDv (by omega) hroom

/-- Actual common-coordinate inverse response of 2q original sources.
The moment is evaluated before any absolute bound on its full signed palette. -/
theorem integral_mixed_inverseCoordinateProduct_abs_le
    (τ : Copy J  →  FramedShape) (hshape : ∀i,ProperHorizontalShape (τ i))
    (Dv d m : ℕ) (hq : 0 < Fintype.card J)
    (hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv)
    (hd : 2000  ≤  d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (cutoff : Copy J  →  ℕ) (M : ℕ) (hcutoff : ∀i,cutoff i  ≤  M) (a : Fin d)
    (hroom : Scalar.ratio (∑i : Copy J,(τ i).squares) (Fintype.card (Copy J))
      (ordinaryTerminalOwnSurplusCap τ M) d  ≤  1/2) :
    |∫v : Fin m  →  Fin d  →  ℝ,
      (∏i : Copy J,sourceVector v (τ i) (MPInverse.mpInversePolynomial γ (cutoff i)) a)
      ∂gaussianSample d m|  ≤ 
      (d : ℝ)^(-((Fintype.card J : ℕ) : ℤ))*
        (Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*
          ((Fintype.card J*Dv : ℕ) : ℝ)^2)^(2*Fintype.card J) := by
  simp_rw [sourceVector_apply]
  exact (integral_inverseCoordinateProduct_abs_le_own_profiles
    τ hshape d m (by omega) hcal cutoff M hcutoff a).trans
      (ownProfileInverseMass_finite_sum_le_original_source_budget
        τ hshape Dv (ordinaryTerminalOwnSurplusCap τ M) d m
        (Fintype.card (Copy J)*M) hq hDv hd hm hcal hγ0 hγ1 cutoff M a hroom)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Profile

end

/-! ## `coordinate_original_moments` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Combination
open GramRankOne ProperRecursion HorizontalSpaceSupport MPInverse SourceEnergy
open SourceEnergy.Combination SourceCoordinate.TerminalSupport
variable {d m : ℕ}

private theorem coordinate82_copy_card (q : ℕ) : Fintype.card (Copy (Fin q))=2*q := by
  simp only [Copy,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem coordinate82_source_product_poly {I : Type} [Fintype I]
    (τ : I  →  FramedShape) (p : I  →  Polynomial ℝ) (hd : d  ≠  0) (a : Fin d) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ => ∏i : I,sourceVector v (τ i) (p i) a) := by
  simpa only [sourceVector_apply] using diagonalSchurSourcePolynomialProduct_isPolyFn
    (m:=m) hd τ p (fun _=>some a)

/-- Exact scalar moment expansion over the ORIGINAL supported H sources. -/
theorem integral_combinationCoordinate_pow_eq_original_words
    (H : FramedCombination) (p : Polynomial ℝ) (hd : d  ≠  0) (q : ℕ) (a : Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,(combinationVector H p v a)^(2*q) ∂gaussianSample d m)=
      ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),H (word i).val)*
        ∫v : Fin m  →  Fin d  →  ℝ,
          (∏i : Copy (Fin q),sourceVector v (word i).val p a) ∂gaussianSample d m := by
  have he (v : Fin m  →  Fin d  →  ℝ) :
      (combinationVector H p v a)^(2*q)=
        ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),H (word i).val)*
          ∏i : Copy (Fin q),sourceVector v (word i).val p a := by
    rw [combinationVector_eq_original_source_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _=∏_i : Copy (Fin q),∑τ : H.support,H τ.val*sourceVector v τ.val p a := by
        simp only [Finset.prod_const,Finset.card_univ,coordinate82_copy_card]
      _=_ := by rw [Fintype.prod_sum];simp only [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro word hword
    exact ((coordinate82_source_product_poly (fun i : Copy (Fin q)=>(word i).val)
      (fun _=>p) hd a).smul _).integrable

/-- The coefficient cost is exactly the original L1(H) to the power2q. -/
theorem sum_abs_original_source_word_coefficients (H : FramedCombination) (q : ℕ) :
    (∑word : Copy (Fin q)  →  H.support,∏i : Copy (Fin q),|H (word i).val|)=
      (finiteCoefficientL1 H)^(2*q) := by
  have hL : (∑τ : H.support,|H τ.val|)=finiteCoefficientL1 H := by
    simpa only [finiteCoefficientL1,Finsupp.sum,Finset.univ_eq_attach] using
      H.support.sum_attach (fun τ=>|H τ|)
  calc
    _=∏_i : Copy (Fin q),∑τ : H.support,|H τ.val| :=
      (Fintype.prod_sum (fun (_i : Copy (Fin q)) (τ : H.support)=>|H τ.val|)).symm
    _=_ := by simp only [hL,Finset.prod_const,Finset.card_univ,coordinate82_copy_card]

/-- A genuine even coordinate moment for the original H and literal
inverse polynomial, with the original source budget and q^2 scale. -/
theorem integral_combination_inverseCoordinate_even_le
    (H : FramedCombination) (q Dv d m M : ℕ) (A γ : ℝ) (hq : 0 < q)
    (hproper : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv)
    (hL1 : finiteCoefficientL1 H  ≤  A) (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hroom : ∀S ≤ 2*q*Dv,Scalar.ratio S (2*q) (2*(S+2*q*M+2*q)) d  ≤  1/2)
    (a : Fin d) :
    (∫v : Fin m  →  Fin d  →  ℝ,(combinationVector H (mpInversePolynomial γ M) v a)^(2*q)
      ∂gaussianSample d m)  ≤ 
      (d : ℝ)^(-(q : ℤ))*(Scalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*
        ((q*Dv : ℕ) : ℝ)^2)^(2*q) := by
  let p := mpInversePolynomial γ M
  let radius := Scalar.sourceRadiusConstant*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2
  let mass := (d : ℝ)^(-(q : ℤ))*radius^(2*q)
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hmass : 0  ≤  mass := by
    dsimp only [mass,radius,Scalar.sourceRadiusConstant,Scalar.perSourceRadiusConstant]
    positivity
  have hword (word : Copy (Fin q)  →  H.support) :
      |∫v : Fin m  →  Fin d  →  ℝ,
        (∏i : Copy (Fin q),sourceVector v (word i).val p a) ∂gaussianSample d m|  ≤  mass := by
    let τ : Copy (Fin q)  →  FramedShape := fun i=>(word i).val
    have hshape : ∀i,ProperHorizontalShape (τ i) := fun i=>hproper _ (word i).property
    have hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv := fun i=>hsize _ (word i).property
    let S := ∑i : Copy (Fin q),(τ i).squares
    have hs : S  ≤  2*q*Dv := by
      have hb := Scalar.actual_source_square_vertex_budget τ hshape Dv hDv
      rw [coordinate82_copy_card] at hb
      change 3*S+2*q  ≤  (2*q)*Dv at hb
      omega
    have hcap : ordinaryTerminalOwnSurplusCap τ M=2*(S+2*q*M+2*q) := by
      simp only [ordinaryTerminalOwnSurplusCap,
        SourceEnergy.SupportedTerminal.boundedTerminalOwnSurplusCap,
        coordinate82_copy_card,S]
    have hr : Scalar.ratio (∑i : Copy (Fin q),(τ i).squares)
        (Fintype.card (Copy (Fin q))) (ordinaryTerminalOwnSurplusCap τ M) d  ≤  1/2 := by
      rw [coordinate82_copy_card,hcap]
      exact hroom S hs
    have hi := Profile.integral_mixed_inverseCoordinateProduct_abs_le
      τ hshape Dv d m (by simpa only [Fintype.card_fin] using hq)
      hDv hd hm hcal hγ0 hγ1 (fun _=>M) M (fun _=>Nat.le_refl M) a hr
    simpa only [Fintype.card_fin] using hi
  change (∫v : Fin m  →  Fin d  →  ℝ,(combinationVector H p v a)^(2*q)
    ∂gaussianSample d m)  ≤  _
  rw [integral_combinationCoordinate_pow_eq_original_words H p (by omega) q a]
  calc
    _  ≤  ∑word : Copy (Fin q)  →  H.support,
        |(∏i : Copy (Fin q),H (word i).val)*
          ∫v : Fin m  →  Fin d  →  ℝ,
            (∏i : Copy (Fin q),sourceVector v (word i).val p a) ∂gaussianSample d m| :=
      Finset.sum_le_sum (fun word _=>le_abs_self _)
    _ = ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),|H (word i).val|)*
        |∫v : Fin m  →  Fin d  →  ℝ,
          (∏i : Copy (Fin q),sourceVector v (word i).val p a) ∂gaussianSample d m| := by
      simp only [abs_mul,Finset.abs_prod]
    _  ≤  ∑word : Copy (Fin q)  →  H.support,(∏i : Copy (Fin q),|H (word i).val|)*mass :=
      Finset.sum_le_sum (fun word _=>mul_le_mul_of_nonneg_left (hword word)
        (Finset.prod_nonneg (fun i _=>abs_nonneg _)))
    _ = (∑word : Copy (Fin q)  →  H.support,∏i : Copy (Fin q),|H (word i).val|)*mass := by
      rw [Finset.sum_mul]
    _ = (finiteCoefficientL1 H)^(2*q)*mass := by rw [sum_abs_original_source_word_coefficients]
    _  ≤  A^(2*q)*mass := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg H) hL1 _) hmass
    _ = _ := by dsimp only [mass,radius];simp only [mul_pow];ring

/-- The actual diagonal source response, with the original H. -/
noncomputable def coordinateDiagonal (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m  →  Fin d  →  ℝ) : Mat d := Matrix.diagonal (combinationVector H p v)

theorem combinationCoordinate_isPolyFn (H : FramedCombination) (p : Polynomial ℝ)
    (hd : d  ≠  0) (a : Fin d) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>combinationVector H p v a) := by
  simp_rw [combinationVector_eq_original_source_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply IsPolyFn.sum
  intro τ hτ
  have hp : IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>sourceVector v τ.val p a) := by
    simpa only [Fin.prod_univ_one] using coordinate82_source_product_poly
      (fun _ : Fin 1=>τ.val) (fun _=>p) hd a
  exact hp.smul (H τ.val)

theorem coordinateDiagonal_isPolyFn (H : FramedCombination) (p : Polynomial ℝ)
    (hd : d  ≠  0) (i j : Fin d) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ=>coordinateDiagonal H p v i j) := by
  by_cases hij : i=j
  · subst j
    simpa only [coordinateDiagonal,Matrix.diagonal_apply_eq] using
      combinationCoordinate_isPolyFn H p hd i
  · simpa only [coordinateDiagonal,Matrix.diagonal_apply,hij,ite_false] using
      (IsPolyFn.const (0 : ℝ) : IsPolyFn (fun _ : Fin m  →  Fin d  →  ℝ=>(0 : ℝ)))

theorem coordinateDiagonal_isSymm (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m  →  Fin d  →  ℝ) : (coordinateDiagonal H p v).IsSymm :=
  Matrix.isSymm_diagonal _

theorem coordinateDiagonal_trace_pow (H : FramedCombination) (p : Polynomial ℝ)
    (v : Fin m  →  Fin d  →  ℝ) (k : ℕ) :
    (coordinateDiagonal H p v^k).trace=∑a : Fin d,(combinationVector H p v a)^k := by
  simp only [coordinateDiagonal,Matrix.diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply]

/-- The q^2 source scale is paid once; there is no inverse cutoff factor. -/
noncomputable def coordinateMomentRadius (d q Dv : ℕ) (A : ℝ) : ℝ :=
  Scalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2*
    (d : ℝ)^(-1/2 : ℝ)

theorem coordinateMomentRadius_nonneg (d q Dv : ℕ) {A : ℝ} (hA : 0  ≤  A) :
    0  ≤  coordinateMomentRadius d q Dv A := by
  unfold coordinateMomentRadius Scalar.sourceRadiusConstant Scalar.perSourceRadiusConstant
  positivity

private theorem coordinate82_dimension_scale (d q : ℕ) (hd : 0 < d) :
    (d : ℝ)^(-(q : ℤ))=((d : ℝ)^(-1/2 : ℝ))^(2*q) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : ((d : ℝ)^(-1/2 : ℝ))^2=(d : ℝ)⁻¹ := by
    rw [←Real.rpow_mul_natCast hdR.le,
      show (-1/2 : ℝ)*(2 : ℕ)=-1 by norm_num,Real.rpow_neg hdR.le,Real.rpow_one]
  calc
    _=((d : ℝ)⁻¹)^q := by rw [_root_.zpow_neg,zpow_natCast,inv_pow]
    _=_ := by rw [pow_mul,hsq]

/-- The genuine coordinate moments bound the actual diagonal operator
norm moment. No assumed coordinate-count or source-family estimate occurs. -/
theorem integral_coordinateDiagonal_norm_even_le
    (H : FramedCombination) (q Dv d m M : ℕ) (A γ : ℝ) (hq : 0 < q)
    (hproper : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv)
    (hL1 : finiteCoefficientL1 H  ≤  A) (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hroom : ∀S ≤ 2*q*Dv,Scalar.ratio S (2*q) (2*(S+2*q*M+2*q)) d  ≤  1/2) :
    (∫v : Fin m  →  Fin d  →  ℝ,‖coordinateDiagonal H (mpInversePolynomial γ M) v‖^(2*q)
      ∂gaussianSample d m)  ≤  (d : ℝ)*(coordinateMomentRadius d q Dv A)^(2*q) := by
  let p := mpInversePolynomial γ M
  let r := Scalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*((q*Dv : ℕ) : ℝ)^2
  have hpoly := coordinateDiagonal_isPolyFn (d:=d) (m:=m) H p (by omega)
  have htrace := (IsPolyFn.trace_pow hpoly (2*q)).integrable
  have hnorm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun v : Fin m  →  Fin d  →  ℝ=>pow_nonneg
      (norm_nonneg (coordinateDiagonal H p v)) (2*q))) htrace
    (Filter.Eventually.of_forall (fun v=>OriginalEstimatesProof.norm_even_le_symmetric_trace
      (coordinateDiagonal_isSymm H p v) hq))
  have hi (a : Fin d) : Integrable
      (fun v : Fin m  →  Fin d  →  ℝ=>(combinationVector H p v a)^(2*q)) (gaussianSample d m) :=
    ((combinationCoordinate_isPolyFn H p (by omega) a).pow (2*q)).integrable
  calc
    _  ≤  ∫v : Fin m  →  Fin d  →  ℝ,(coordinateDiagonal H p v^(2*q)).trace
        ∂gaussianSample d m := hnorm
    _=∑a : Fin d,∫v : Fin m  →  Fin d  →  ℝ,(combinationVector H p v a)^(2*q)
        ∂gaussianSample d m := by
      simp_rw [coordinateDiagonal_trace_pow]
      exact integral_finsetSum Finset.univ (fun a _=>hi a)
    _  ≤  ∑_a : Fin d,(d : ℝ)^(-(q : ℤ))*r^(2*q) :=
      Finset.sum_le_sum (fun a _=>integral_combination_inverseCoordinate_even_le
        H q Dv d m M A γ hq hproper hsize hL1 hd hm hcal hγ0 hγ1 hroom a)
    _=(d : ℝ)*((d : ℝ)^(-(q : ℤ))*r^(2*q)) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _=_ := by
      rw [coordinate82_dimension_scale d q (by omega)]
      dsimp only [coordinateMomentRadius,r]
      simp only [mul_pow]
      ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Combination

end
