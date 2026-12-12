import graph.polynomial.vertical.column_bias_common
import proof.polynomial.vertical.column.hessian_energy
import graph.polynomial.vertical.centered_pair_energy
import graph.polynomial.vertical.masked_coefficient_bound
import proof.polynomial.vertical.coefficient_threshold
import graph.polynomial.vertical.radial_pin

/-!
# Endpoint

This module collects the following parts, each in its own section:

- `coefficient_refresh`: Total two-column variation of the actual same-row square coefficients
- `centered_pair_budget`: Uniform exterior second-moment budget for every pair of marked columns
- `masked_threshold`: Calibrating the physical-column mask at polynomial degree
- `endpoint`: The vertical comparison at polynomial degree for both calibrated samples
-/

/-! ## `coefficient_refresh` -/

section

/-! # Total two-column variation of the actual same-row square coefficients -/
open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof PhysicalColumnLeverage VerticalLongNormalOccupied
  HorizontalSpaceSupport GaussianPolynomialEnergy DoubleHitMoments RemainingScaffold.InitialUsedColumn
local notation "K" => polynomialDegree

theorem horizontal_coefficient_refresh_energy {M : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d=>aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,
      (∑i : Fin d,∑j∈Finset.univ.erase i,∫v : Fin (M d)→ Fin d→ℝ,
        coefficientRefreshCost (horizontalSource c d) v i j ∂gaussianSample d (M d))≤ A*(d:ℝ)^3*(K d:ℝ)^16 := by
  obtain ⟨A,hA,h⟩ := horizontal_measured_third_energy c ha hc hv
  refine ⟨A,hA,?_⟩
  filter_upwards [h,hc,eventually_ge_atTop (1:ℕ)] with d hh h1 hd
  let H := horizontalSource c d
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  apply (coefficient_refresh_energy hd H (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns (horizontalSpace_support hH τ hτ))).trans
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)⁻¹)).trans_eq
  have hp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  field_simp

theorem horizontal_pair_refresh_energy {M : ℕ→ℕ} (c : ℕ→ℕ→ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d=>aspect d (M d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,∀i j : Fin d,i≠j →
      (∫v : Fin (M d)→ Fin d→ℝ,coefficientRefreshCost (horizontalSource c d) v i j ∂gaussianSample d (M d))≤ A*(d:ℝ)*(K d:ℝ)^16 := by
  obtain ⟨A,hA,h⟩ := horizontal_coefficient_refresh_energy c ha hc hv
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [h,hc,eventually_ge_atTop (2:ℕ)] with d hh h1 hd i j hij
  let H := horizontalSource c d
  have hH : H∈horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  rw [total_refresh_energy_eq (by omega) H (fun τ hτ=>InitialRootedWick.horizontal_source_regularColumns
    (horizontalSpace_support hH τ hτ)) i j hij] at hh
  have h2 : (2:ℝ)≤ d := by exact_mod_cast hd
  have hpos : 0<(d:ℝ)*((d:ℝ)-1) := mul_pos (by linarith) (by linarith)
  apply (mul_le_mul_iff_right₀ hpos).mp
  apply hh.trans
  nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (by positivity : 0≤ A*(d:ℝ)^2*(K d:ℝ)^16)]

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `centered_pair_budget` -/

section

/-! # Uniform exterior second-moment budget for every pair of marked columns -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical NNReal
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof HorizontalSpaceSupport GaussianLinearHilbertMoment
local notation "K" => polynomialDegree

theorem horizontal_centered_pair_budget {M : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 M (fun d => aspect d (M d)))
    (hc : ∀ᶠ d in atTop,c d 1=0) (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (M d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    ∃A : ℝ,0≤ A ∧ ∀ᶠ d in atTop,∀i j : Fin d,i≠j →
      (∫v : Fin (M d) → Fin d → ℝ,(∫x,receiverMass (centeredPairResponse (horizontalSource c d) v i j x)
        ∂iidGaussian (Fin (M d)) (d:ℝ≥0)⁻¹) ∂gaussianSample d (M d)) ≤ A*(d:ℝ)*(K d:ℝ)^16 := by
  obtain ⟨A,hA,h⟩ := horizontal_pair_refresh_energy c ha hc hv
  refine ⟨A,hA,?_⟩
  filter_upwards [h,hc] with d he h1 i j hij
  exact (centered_pair_mean_energy_le_refresh _ (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns
    (horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)) τ hτ)) hij).trans (he i j hij)

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `masked_threshold` -/

section

/-! # Calibrating the physical-column mask at polynomial degree -/

open Filter Topology MeasureTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof RadialRowDecoupling
  VerticalLongFiniteCoefficients
local notation "K" => polynomialDegree

noncomputable def columnSupportCap (d : ℕ) := 3*((12*K d+2)*polynomialWitness.size d)+1

theorem mask_multiplier_le_two {k N : ℕ} (hk : k≤ N) : |((1-sparseRootRate N)^k)⁻¹|≤2 := by
  let p := sparseRootRate N
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  have hNp : ((N:ℝ)+1)*p=1/2 := by dsimp [p,sparseRootRate];field_simp
  have hprod : (k:ℝ)*p≤1/2 := hNp ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show k≤ N+1 by omega) : (k:ℝ)≤(N:ℝ)+1) hp.le
  have hpow : 1/2≤(1-p)^k := by
    have h := one_add_mul_le_pow (a := -p) (by dsimp only [p];linarith only [hu]) k
    rw [←sub_eq_add_neg] at h
    linarith only [h,hprod]
  have hg : 0<(1-p)^k := pow_pos (by dsimp only [p];linarith only [hu]) _
  rw [abs_of_pos (inv_pos.mpr hg)]
  exact (inv_le_iff_one_le_mul₀ hg).mpr (by linarith only [hpow])

theorem horizontal_mask_support (c : ℕ → ℕ → ℝ) (d : ℕ) (hc : c d 1=0) :
    ∀τ∈(horizontalSource c d).support,τ.RegularColumns ∧ τ.interior+2≤ columnSupportCap d := by
  intro τ hτ
  have h := properHorizontalPolynomial_support_vertexCount (activationCoefficients (K d)) (12*K d+2)
    (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) (polynomialWitness.size d)
    (retained_support_cost _ _ _ _) τ hτ
  change τ.squares+(τ.interior+2)≤ columnSupportCap d at h
  refine ⟨InitialRootedWick.horizontal_source_regularColumns
    (HorizontalSpaceSupport.horizontalSpace_support (properHorizontalPolynomial_mem_horizontalSpace _ _ _
      (retained_support_proper _ _ _ _ hc)) τ hτ),by omega⟩

theorem coefficient_variation_of_masks {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ) (A : ℝ) (hA : 0≤ A)
    (hm : ∀ᶠ d : ℕ in atTop,∃Q : (Fin d → Bool) → (Fin (m d) → Fin d → ℝ) → (Fin (m d) → ℝ) → Mat (m d),
      MaskedCoefficientEstimate (horizontalSource c d) (sparseRootRate (columnSupportCap d)) (A*(d:ℝ)*(K d:ℝ)^16) Q) :
    CoefficientVariationBound m (horizontalSource c) := by
  let C := 45*(polynomialSizeCutoff+1)+10
  let L := 4*(2*C)^4*256*A
  have ht := (polynomialDegree.pow_div_dimension 24 (t:=23/50) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)
  apply feedback_good_of_rate (by simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (ht.const_mul L))
  filter_upwards [hm,eventually_ge_atTop (1:ℕ),polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d h hd hk
  obtain ⟨Q,hQ⟩ := h
  let N := columnSupportCap d
  let p := sparseRootRate N
  have hd0 := Nat.cast_pos (α:=ℝ).mpr hd
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  have hF := masked_coefficient_failure (m:=m d) hd (horizontalSource c d) hp hu.le Q hQ
    (ρ:=(d:ℝ)^(49/25:ℝ)) (Real.rpow_pos_of_pos hd0 _)
  apply hF.trans
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨_,_,hN,_,_,_⟩ := coordinate_witness_dimensions (N:=0) hk (Nat.zero_le _)
  change (N:ℝ)+1≤ C*(K d:ℝ)^2 at hN
  have hcap : (p^2)⁻¹^2 ≤ (2*C)^4*(K d:ℝ)^8 := by
    change ((1/(2*((N:ℝ)+1)))^2)⁻¹^2≤_
    simp only [one_div,inv_pow,inv_inv,←pow_mul]
    apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ)≤2)) 4).trans_eq
    ring
  have hpow : (Real.sqrt d*(d:ℝ))/(d:ℝ)^(49/25:ℝ)=((d:ℝ)^(23/50:ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add_one hd0.ne',←Real.rpow_sub hd0,←Real.rpow_neg hd0.le];norm_num
  change 4*(p^2)⁻¹^2*(Real.sqrt d*256*(A*d*(K d:ℝ)^16))/(d:ℝ)^(49/25:ℝ) ≤ L*((K d:ℝ)^24/(d:ℝ)^(23/50:ℝ))
  calc
    _ ≤ 4*((2*C)^4*(K d:ℝ)^8)*(Real.sqrt d*256*(A*d*(K d:ℝ)^16))/(d:ℝ)^(49/25:ℝ) := by gcongr
    _ = L*(K d:ℝ)^24*((Real.sqrt d*(d:ℝ))/(d:ℝ)^(49/25:ℝ)) := by dsimp only [L];ring
    _ = _ := by rw [hpow];ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `endpoint` -/

section

/-! # The vertical comparison at polynomial degree for both calibrated samples -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph PhysicalColumnLeverage ProperRecursion OriginalEstimatesProof RadialRowDecoupling
local notation "K" => polynomialDegree

theorem horizontal_coefficient_variation {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1) :
    CoefficientVariationBound m (horizontalSource c) := by
  obtain ⟨A,hA,hpair⟩ := horizontal_centered_pair_budget c ha hc hv
  apply coefficient_variation_of_masks c (4*A) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),hc,hpair] with d hd h1 he
  let N := columnSupportCap d
  let p := sparseRootRate N
  obtain ⟨hp,hu⟩ := sparseRootRate_bounds N
  refine ⟨maskedSquareResponse (horizontalSource c d) p,?_⟩
  have h := maskedSquareResponse_estimate (m:=m d) hd (horizontalSource c d) N (horizontal_mask_support c d h1)
    p 2 (A*(d:ℝ)*(K d:ℝ)^16) hp.ne' (sub_pos.mpr hu).ne' (by norm_num) (by positivity)
    (fun _ hk => mask_multiplier_le_two hk) he
  convert h using 1
  ring

noncomputable def polynomialVerticalComparison {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ)
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (hc : ∀ᶠ d in atTop,c d 1=0)
    (hv : ∀ᶠ d in atTop,leadingVariance (aspect d (m d))
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))≤1)
    (hdel : DeletedColumnWindow m) (hrow : FullProjectionRowBound m (horizontalSource c)) : VerticalComparison m c :=
  verticalComparisonOfCenteredMeans c ha hc hv hdel hrow
    (centered_means_of_coefficient_variation c ha hdel hc hv (horizontal_coefficient_variation c ha hc hv))

/-- The actual primal vertical error has a deterministic radius o(K⁻³) with probability tending to one. -/
noncomputable def primalVerticalComparison : VerticalComparison polynomialWitness.sampleMinus polynomialWitness.primalCoefficients :=
  polynomialVerticalComparison _ polynomialWitness.endpointPrimalAdmissible
    (polynomialWitness.eventually_primal_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_primal_variance.mono fun _ h => h.2)
    deleted_column_at_calibrated_samples.1 inverse_projection_rows_at_calibrated_samples.1

/-- The same vertical estimate at the actual dual sample size. -/
noncomputable def dualVerticalComparison : VerticalComparison polynomialWitness.samplePlus polynomialWitness.dualCoefficients :=
  polynomialVerticalComparison _ polynomialWitness.endpointDualAdmissible
    (polynomialWitness.eventually_dual_coefficients.mono fun _ h => h.1)
    (polynomialWitness.eventually_dual_variance.mono fun _ h => h.2)
    deleted_column_at_calibrated_samples.2 inverse_projection_rows_at_calibrated_samples.2

end EllipsoidFitting.Quantitative.polynomialWitness

end
