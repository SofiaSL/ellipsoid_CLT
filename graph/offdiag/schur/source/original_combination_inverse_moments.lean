import graph.offdiag.schur.source.ordinary_terminal_family_sum
import graph.offdiag.schur.source.energy_component_adapter

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination
open ProperRecursion InitialWrapHermite HorizontalSpaceSupport MPInverse

private noncomputable def originalMoment81_sources {k : ℕ}
    (H : FramedCombination) (word : Fin k  →  SourcePair H) : Copy (Fin k)  →  FramedShape :=
  fun i=>if i.2=0 then (word i.1).1.val else (word i.1).2.val

private theorem originalMoment81_sources_mem {k : ℕ}
    (H : FramedCombination) (word : Fin k  →  SourcePair H) (i : Copy (Fin k)) :
    originalMoment81_sources H word i ∈ H.support := by
  unfold originalMoment81_sources
  split_ifs
  · exact (word i.1).1.property
  · exact (word i.1).2.property

private theorem originalMoment81_block_eq_pair {k d m : ℕ}
    (H : FramedCombination) (word : Fin k  →  SourcePair H) (p : ℝ[X])
    (v : Fin m  →  Fin d  →  ℝ) (b : Fin k) :
    sourceEnergyBlock v (originalMoment81_sources H word) (fun _=>p) b=
      pairEnergy H p (word b) v := by
  simp only [sourceEnergyBlock,originalMoment81_sources,ite_true,
    show (1 : Fin 2)  ≠  0 by decide,ite_false,pairEnergy]

/-- The actual original H-source energy mean. The genuine mixed two-source
family is evaluated first; its original pair coefficients cost L1(H)^2 once. -/
theorem integral_combination_inverseEnergy_mean_le
    (H : FramedCombination) (Dv d m M : ℕ) (A γ : ℝ)
    (hproper : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv)
    (hL1 : finiteCoefficientL1 H  ≤  A) (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hroom : ∀S ≤ 2*Dv,MeanScalar.ratio S (2*(S+2*M+2)) d  ≤  1/2) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      combinationEnergy H (mpInversePolynomial γ M) v ∂gaussianSample d m)  ≤ 
      (FourthScalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*(Dv : ℝ)^2)^2 := by
  let p := mpInversePolynomial γ M
  let radius := FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hpair (t : SourcePair H) :
      |∫v : Fin m  →  Fin d  →  ℝ,pairEnergy H p t v ∂gaussianSample d m|  ≤  radius^2 := by
    let word : Fin 1  →  SourcePair H := fun _=>t
    let τ := originalMoment81_sources H word
    have hshape : ∀i,ProperHorizontalShape (τ i) :=
      fun i=>hproper _ (originalMoment81_sources_mem H word i)
    have hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv :=
      fun i=>hsize _ (originalMoment81_sources_mem H word i)
    let s := ∑i : Copy (Fin 1),(τ i).squares
    have hs : s  ≤  2*Dv := by
      have hb := MeanScalar.actual_two_source_square_budget τ hshape Dv hDv
      change 3*s+2  ≤  2*Dv at hb
      omega
    have hcap : SupportedTerminal.boundedTerminalOwnSurplusCap τ M=2*(s+2*M+2) := by
      simp only [SupportedTerminal.boundedTerminalOwnSurplusCap,
        show Fintype.card (Copy (Fin 1))=2 by simp [Copy],s]
    have hr : MeanScalar.ratio (∑i : Copy (Fin 1),(τ i).squares)
        (SupportedTerminal.boundedTerminalOwnSurplusCap τ M) d  ≤  1/2 := by
      rw [hcap]
      exact hroom s hs
    have hi := InverseMoments.integral_mixed_mean_inverseEnergy_abs_le
      τ hshape Dv d m hDv hd hm hcal hγ0 hγ1 (fun _=>M) M
      (fun _=>Nat.le_refl M) hr
    change |∫v : Fin m  →  Fin d  →  ℝ,
      ∏b : Fin 1,sourceEnergyBlock v (originalMoment81_sources H word) (fun _=>p) b
      ∂gaussianSample d m|  ≤  radius^2 at hi
    simp_rw [originalMoment81_block_eq_pair] at hi
    simpa only [Fin.prod_univ_one] using hi
  change (∫v : Fin m  →  Fin d  →  ℝ,combinationEnergy H p v ∂gaussianSample d m)  ≤  _
  rw [integral_combinationEnergy_eq_original_pairs H p (by omega : d  ≠  0)]
  calc
    _  ≤  ∑t : SourcePair H,
        |pairCoefficient H t*(∫v : Fin m  →  Fin d  →  ℝ,pairEnergy H p t v ∂gaussianSample d m)| :=
      Finset.sum_le_sum (fun t _=>le_abs_self _)
    _ = ∑t : SourcePair H,|pairCoefficient H t| *
        |∫v : Fin m  →  Fin d  →  ℝ,pairEnergy H p t v ∂gaussianSample d m| := by
      simp only [abs_mul]
    _  ≤  ∑t : SourcePair H,|pairCoefficient H t| *radius^2 :=
      Finset.sum_le_sum (fun t _=>mul_le_mul_of_nonneg_left (hpair t) (abs_nonneg _))
    _ = (∑t : SourcePair H,|pairCoefficient H t|)*radius^2 := by rw [Finset.sum_mul]
    _ = (finiteCoefficientL1 H)^2*radius^2 := by rw [sum_abs_original_pair_coefficients]
    _  ≤  A^2*radius^2 := mul_le_mul
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg H) hL1 2) (le_refl _)
      (sq_nonneg radius) (pow_nonneg hA 2)
    _ = _ := by dsimp only [radius];ring

/-- The actual FOURTH CENTRAL energy moment retains all four whole-BLOCK
centering gates inside the genuine mixed family. Its eight original source
coefficients cost L1(H)^8 once, before the final C4 radius is formed. -/
theorem integral_combination_inverseEnergy_centered_fourth_le
    (H : FramedCombination) (Dv d m M : ℕ) (A γ : ℝ)
    (hproper : ∀τ∈H.support,ProperHorizontalShape τ)
    (hsize : ∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv)
    (hL1 : finiteCoefficientL1 H  ≤  A) (hd : 2000  ≤  d) (hm : 0 < m)
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 1/4  ≤  γ) (hγ1 : γ  ≤  3/4)
    (hroom : ∀S ≤ 8*Dv,FourthScalar.ratio S (2*(S+8*M+8)) d  ≤  1/2) :
    (∫v : Fin m  →  Fin d  →  ℝ,
      (combinationEnergy H (mpInversePolynomial γ M) v-
        ∫w : Fin m  →  Fin d  →  ℝ,
          combinationEnergy H (mpInversePolynomial γ M) w ∂gaussianSample d m)^4
      ∂gaussianSample d m)  ≤ 
      (d : ℝ)^(-2 : ℤ)*
        (FourthScalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*(Dv : ℝ)^2)^8 := by
  let p := mpInversePolynomial γ M
  let radius := FourthScalar.sourceRadiusConstant*(27 : ℝ)^Dv*(Dv : ℝ)^2
  let mass := (d : ℝ)^(-2 : ℤ)*radius^8
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hmass : 0  ≤  mass := by
    dsimp only [mass]
    exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg (by
      dsimp only [radius,FourthScalar.sourceRadiusConstant]
      positivity) _)
  have hword (word : Fin 4  →  SourcePair H) :
      |∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin 4,
        (pairEnergy H p (word b) v-
          ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p (word b) w ∂gaussianSample d m)
        ∂gaussianSample d m|  ≤  mass := by
    let τ := originalMoment81_sources H word
    have hshape : ∀i,ProperHorizontalShape (τ i) :=
      fun i=>hproper _ (originalMoment81_sources_mem H word i)
    have hDv : ∀i,(τ i).toShape.vertexCount  ≤  Dv :=
      fun i=>hsize _ (originalMoment81_sources_mem H word i)
    let s := ∑i : Copy (Fin 4),(τ i).squares
    have hs : s  ≤  8*Dv := by
      have hb := FourthScalar.actual_eight_source_square_budget τ hshape Dv hDv
      change 3*s+8  ≤  8*Dv at hb
      omega
    have hcap : SupportedTerminal.boundedTerminalOwnSurplusCap τ M=2*(s+8*M+8) := by
      simp only [SupportedTerminal.boundedTerminalOwnSurplusCap,
        show Fintype.card (Copy (Fin 4))=8 by simp [Copy],s]
    have hr : FourthScalar.ratio (∑i : Copy (Fin 4),(τ i).squares)
        (SupportedTerminal.boundedTerminalOwnSurplusCap τ M) d  ≤  1/2 := by
      rw [hcap]
      exact hroom s hs
    have hi := InverseMoments.integral_mixed_centered_four_inverseEnergy_abs_le
      τ hshape Dv d m hDv hd hm hcal hγ0 hγ1 (fun _=>M) M
      (fun _=>Nat.le_refl M) hr
    change |∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin 4,
      (sourceEnergyBlock v (originalMoment81_sources H word) (fun _=>p) b-
        ∫w : Fin m  →  Fin d  →  ℝ,
          sourceEnergyBlock w (originalMoment81_sources H word) (fun _=>p) b
          ∂gaussianSample d m) ∂gaussianSample d m|  ≤  mass at hi
    simpa only [originalMoment81_block_eq_pair] using hi
  change (∫v : Fin m  →  Fin d  →  ℝ,
    (combinationEnergy H p v-∫w : Fin m  →  Fin d  →  ℝ,combinationEnergy H p w
      ∂gaussianSample d m)^4 ∂gaussianSample d m)  ≤  _
  rw [integral_centered_combinationEnergy_pow_eq_original_pairs H p (by omega : d  ≠  0) 4]
  calc
    _  ≤  ∑word : Fin 4  →  SourcePair H,
        |(∏b : Fin 4,pairCoefficient H (word b))*
          (∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin 4,
            (pairEnergy H p (word b) v-
              ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p (word b) w ∂gaussianSample d m)
            ∂gaussianSample d m)| := Finset.sum_le_sum (fun word _=>le_abs_self _)
    _ = ∑word : Fin 4  →  SourcePair H,(∏b : Fin 4,|pairCoefficient H (word b)|)*
        |∫v : Fin m  →  Fin d  →  ℝ,∏b : Fin 4,
          (pairEnergy H p (word b) v-
            ∫w : Fin m  →  Fin d  →  ℝ,pairEnergy H p (word b) w ∂gaussianSample d m)
          ∂gaussianSample d m| := by simp only [abs_mul,Finset.abs_prod]
    _  ≤  ∑word : Fin 4  →  SourcePair H,(∏b : Fin 4,|pairCoefficient H (word b)|)*mass :=
      Finset.sum_le_sum (fun word _=>mul_le_mul_of_nonneg_left (hword word)
        (Finset.prod_nonneg (fun b _=>abs_nonneg _)))
    _ = (∑word : Fin 4  →  SourcePair H,∏b : Fin 4,|pairCoefficient H (word b)|)*mass :=
      by rw [Finset.sum_mul]
    _ = (finiteCoefficientL1 H)^8*mass := by
      rw [sum_abs_original_pair_word_coefficients H 4]
    _  ≤  A^8*mass := mul_le_mul
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg H) hL1 8) (le_refl _)
      hmass (pow_nonneg hA 8)
    _ = _ := by dsimp only [mass,radius];ring

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Combination
