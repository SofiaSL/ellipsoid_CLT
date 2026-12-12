import graph.offdiag.schur.source.paired_root
import graph.offdiag.schur.source.energy_component_adapter

/-!
# Polynomial energy probability

This module collects the following parts, each in its own section:

- `energy_mass_scales`
- `polynomial_energy_probability`
-/

/-! ## `energy_mass_scales` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass
open GramRankOne InitialWrapHermite SchurSourcePhysical HorizontalSpaceSupport
variable {J : Type} [Fintype J] {d m : ℕ}

/-- Query components are a literal quotient of the SAME root constraint
vertices. No source-copy coordinate-connectivity is assumed. -/
theorem queryComponentCount_le_rootConstraintComponents
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : RawPairing τ l (fun _=>0)) :
    Components.queryComponentCount τ l P  ≤ 
      (rootConstraintComponents τ l (fun _=>0) P).card := by
  have h := Nat.card_le_card_of_surjective
    (Quotient.mk (Components.querySetoid τ l P)) Quotient.mk_surjective
  change Components.queryComponentCount τ l P  ≤  Nat.card (Components.RootVertex τ l P) at h
  simpa only [Components.RootVertex,Nat.card_eq_fintype_card,Fintype.card_coe] using h

/-- The UNCENTERED paired energy palette has no power of d at own u=0.
In particular this provides the correct per-pairing scale for its mean.
No whole-block survivor is assumed or needed for this weaker estimate. -/
theorem pairedRootMass_abs_le_uncentered_own_surplus
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    |pairedRootMass τ l P d m|  ≤ 
      ((2 : ℝ)^Fintype.card J*
        (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
          (d : ℝ)^(-(pairedRootOwnSurplus τ l P : ℤ)) := by
  have hγ : 0  ≤  γ/2 := by rw [←hcal];positivity
  have hA : 0  ≤  (2 : ℝ)^Fintype.card J*
      (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)) :=
    mul_nonneg (by positivity) (pow_nonneg hγ _)
  by_cases hz : pairedRootMass τ l P d m=0
  · rw [hz,abs_zero]
    exact mul_nonneg hA (zpow_nonneg (Nat.cast_nonneg d) _)
  · have hu := pairedRootOwnSurplus_spec_of_mass_ne_zero hd.ne' τ l hshape P hz
    have hcg := queryComponentCount_le_rootConstraintComponents τ l P
    have hg := rootConstraintComponents_card_le_energyBlocks_of_paired_mass_ne_zero
      (d:=d) (m:=m) hd.ne' τ l P hz
    have hexp : 1+(Components.queryComponentCount τ l P : ℤ)-
        generatedComponentDeficit τ l (fun _=>0) P  ≤ 
          -(pairedRootOwnSurplus τ l P : ℤ) := by
      rw [hu]
      omega
    have hd1 : (1 : ℝ)  ≤  d := by exact_mod_cast hd
    exact (pairedRootMass_abs_le_component_dimension τ l P hd hcal).trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hd1 hexp) hA)

/-- Unsquaring the honest block-centered dimension gain retains the
square root in the surplus. There is no unsupported full power d^-u. -/
theorem pairedRootMass_abs_le_centered_own_sqrt
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : Wick.isolatedCopies (Components.slotBlock τ l) P=∅) :
    |pairedRootMass τ l P d m|  ≤ 
      ((2 : ℝ)^Fintype.card J*
        (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
          Real.sqrt ((d : ℝ)^(-((Fintype.card J+pairedRootOwnSurplus τ l P : ℕ) : ℤ))) := by
  have hγ : 0  ≤  γ/2 := by rw [←hcal];positivity
  let A := (2 : ℝ)^Fintype.card J*
    (γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P))
  have hA : 0  ≤  A := mul_nonneg (by positivity) (pow_nonneg hγ _)
  have hD : 0 ≤ (d : ℝ)^(-((Fintype.card J+pairedRootOwnSurplus τ l P : ℕ) : ℤ)) :=
    zpow_nonneg (Nat.cast_nonneg d) _
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hD]
  exact pairedRootMass_sq_le_own_dimension τ l hshape P hd hcal hP

private theorem energyMass80_sqrt_dimension_split (hd : 0 < d) (u : ℕ) :
    Real.sqrt ((d : ℝ)^(-((4+u : ℕ) : ℤ)))=
      (d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u := by
  have hdR : (d : ℝ)  ≠  0 := by exact_mod_cast hd.ne'
  have h0 : 0  ≤  (d : ℝ)^(-2 : ℤ) := zpow_nonneg (Nat.cast_nonneg d) _
  have hi : 0  ≤  (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hpow : ((Real.sqrt ((d : ℝ)⁻¹))^u)^2=((d : ℝ)⁻¹)^u := by
    rw [←pow_mul,show u*2=2*u by omega,pow_mul,Real.sq_sqrt hi]
  have hz : (d : ℝ)^(-((4+u : ℕ) : ℤ))=
      ((d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^u)^2 := by
    rw [mul_pow,hpow]
    have hs : ((d : ℝ)^(-2 : ℤ))^2=(d : ℝ)^(-4 : ℤ) := by
      rw [pow_two,←zpow_add₀ hdR]
      norm_num
    rw [hs,inv_pow,←zpow_natCast,←zpow_neg,←zpow_add₀ hdR]
    congr 1
    push_cast
    ring
  rw [hz,Real.sqrt_sq (mul_nonneg h0 (pow_nonneg (Real.sqrt_nonneg _) _))]

/-- Four centered energy blocks (eight original sources) give the
required per-raw d^-2 scale, with the honest geometric own-surplus factor.
This is a palette estimate, before any family/profile/resolvent summation. -/
theorem pairedRootMass_abs_le_fourth_centered_scale
    (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (hshape : ∀i,ProperHorizontalShape (τ i))
    (P : RawPairing τ l (fun _=>0)) (hJ : Fintype.card J=4) (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ)
    (hP : Wick.isolatedCopies (Components.slotBlock τ l) P=∅) :
    |pairedRootMass τ l P d m|  ≤ 
      ((16 : ℝ)*(γ/2)^Nat.card (Quotient (rowSetoid τ l (fun _=>0) P)))*
        (d : ℝ)^(-2 : ℤ)*(Real.sqrt ((d : ℝ)⁻¹))^(pairedRootOwnSurplus τ l P) := by
  have h := pairedRootMass_abs_le_centered_own_sqrt τ l hshape P hd hcal hP
  rw [hJ,energyMass80_sqrt_dimension_split hd] at h
  norm_num only [show (2 : ℝ)^4=16 by norm_num] at h
  simpa only [mul_assoc] using h

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.DimensionMass

end

/-! ## `polynomial_energy_probability` -/

section

open Matrix MeasureTheory Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability
open Combination
variable {d m : ℕ}

theorem combinationEnergy_isPolyFn (H : ProperRecursion.FramedCombination)
    (p : Polynomial ℝ) (hd : d  ≠  0) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ => combinationEnergy H p v) := by
  simp_rw [combinationEnergy_eq_original_pair_sum]
  exact IsPolyFn.sum Finset.univ (fun t _ => (pairEnergy_isPolyFn H p t hd).smul _)

theorem combinationEnergy_nonneg (H : ProperRecursion.FramedCombination)
    (p : Polynomial ℝ) (v : Fin m  →  Fin d  →  ℝ) : 0  ≤  combinationEnergy H p v := by
  change 0  ≤  combinationVector H p v ⬝ᵥ combinationVector H p v
  simpa using dotProduct_star_self_nonneg (combinationVector H p v)

/-- The elementary probability step for an actual nonnegative polynomial
energy. Its two moment hypotheses must be supplied by the genuine centered
and uncentered families; this lemma does not assert either moment bound. -/
theorem polynomial_energy_failure_le_from_mean_and_fourth
    (U : (Fin m  →  Fin d  →  ℝ)  →  ℝ) (hpoly : IsPolyFn U)
    (hU : ∀ v, 0  ≤  U v) {B : ℝ} (hB : 0  ≤  B)
    (hmean : (∫ v, U v ∂gaussianSample d m)  ≤  B^2)
    (hfourth : (∫ v, (U v - ∫ w, U w ∂gaussianSample d m)^4
      ∂gaussianSample d m)  ≤  (d : ℝ)^(-2 : ℤ)*B^8) :
    gaussianSample d m {v | 9*B^2 < U v}  ≤ 
      ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) := by
  have hint := hpoly.integrable
  by_cases hBzero : B = 0
  · subst B
    have hi : (∫ v, U v ∂gaussianSample d m) = 0 :=
      le_antisymm (by simpa using hmean) (integral_nonneg hU)
    have hae := (integral_eq_zero_iff_of_nonneg hU hint).mp hi
    have hz : gaussianSample d m {v | 9*(0 : ℝ)^2 < U v} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with v hv
      change U v = 0 at hv
      simp [hv]
    rw [hz]
    exact bot_le
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBzero)
  have hden : 0 < (8*B^2)^4 := by positivity
  have hcenter : IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ =>
      U v - ∫ w, U w ∂gaussianSample d m) := by
    simpa only [sub_eq_add_neg] using hpoly.add
      (IsPolyFn.const (-(∫ w, U w ∂gaussianSample d m)))
  have hi := (hcenter.pow 4).integrable
  have hsub (v : Fin m  →  Fin d  →  ℝ) (hv : 9*B^2 < U v) :
      1  ≤  (U v - ∫ w, U w ∂gaussianSample d m)^4/(8*B^2)^4 := by
    have hb : 8*B^2  ≤  U v - ∫ w, U w ∂gaussianSample d m := by
      linarith only [hmean, hv]
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (by positivity : (0 : ℝ)  ≤  8*B^2) hb 4
  have halg (a : ℝ) : a*B^8/(8*B^2)^4 = a/4096 := by
    field_simp [hBzero]
    ring
  calc
    _  ≤  ENNReal.ofReal (∫ v, (U v - ∫ w, U w ∂gaussianSample d m)^4/(8*B^2)^4
        ∂gaussianSample d m) :=
      (hi.div_const _).measure_le_integral
        (Filter.Eventually.of_forall (fun v =>
          div_nonneg (by positivity) hden.le)) hsub
    _  ≤  ENNReal.ofReal (((d : ℝ)^(-2 : ℤ)*B^8)/(8*B^2)^4) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right hfourth hden.le
    _ = _ := congrArg ENNReal.ofReal (halg _)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability

end
