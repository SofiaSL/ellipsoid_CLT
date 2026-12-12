import graph.vertical.graph.chaos_membership
import graph.centered.semicircle
import graph.horizontal.initial_collision_decomposition
import graph.vertical.gaussian.pair_collision_probability
import graph.original.estimates_budgets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.normal.occupied_high_moment
import graph.vertical.initial.hermite_wick

/-!
# Signed normal occupied high moment

This module collects the following parts, each in its own section:

- `framed_degree_chaos`
- `framed_slice_symmetry`
- `leverage_probability_scales`
- `rh_slow_rate_envelope`
- `signed_normal_occupied_high_moment`
-/

/-! ## `framed_degree_chaos` -/

section

open Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative ProperRecursion HorizontalSpaceSupport GaussianGraphChaos GaussianMehler
open OriginalEstimatesProof

private theorem properHorizontal_balanced {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.Balanced := by
  obtain ⟨j,hj,ts,hp,rfl⟩:=hτ
  apply FramedShape.chain_balanced
  · intro h
    have hl:=congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hl
    omega
  · intro σ hσ
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
    exact Cactus.encode_balanced (ts i)

private theorem properHorizontal_regularColumns {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    τ.RegularColumns := by
  obtain ⟨j,hj,ts,hp,rfl⟩:=hτ
  apply FramedShape.chain_regularColumns
  · intro h
    have hl:=congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hl
    omega
  · intro σ hσ
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hσ
    exact Cactus.encode_regularColumns (ts i)

/-- The original horizontal source has exactly four Fourier slots per
square; no bounding or surrogate source replaces its actual degree. -/
theorem properHorizontal_graphChaosDegree {τ : FramedShape} (hτ : ProperHorizontalShape τ) :
    graphChaosDegree τ.toShape=4*τ.squares := by
  rw [framed_regular_graphChaosDegree τ (properHorizontal_regularColumns hτ)]
  have hb:=properHorizontal_balanced hτ
  unfold FramedShape.Balanced at hb
  omega

@[simp] theorem framedSquareSlice_support (H : FramedCombination) (n : ℕ) :
    (framedSquareSlice H n).support=H.support.filter (fun τ=>τ.squares=n) := rfl

theorem framedSquareSlice_support_subset (H : FramedCombination) (n : ℕ) :
    (framedSquareSlice H n).support⊆H.support := Finset.filter_subset _ _

/-- Every entire signed source slice, retaining all same-degree graph
cancellations, is an actual homogeneous Gaussian chaos. -/
theorem framedPolynomial_squareSlice_mem_chaos (H : FramedCombination)
    (hH : ∀τ∈H.support,ProperHorizontalShape τ) (n d m : ℕ) (i j : Fin d) :
    framedPolynomial d m (framedSquareSlice H n) i j∈chaosSubmodule d (4*n) := by
  simp only [framedPolynomial,Finsupp.linearCombination_apply,Finsupp.sum,
    Matrix.sum_apply,Matrix.smul_apply]
  apply Submodule.sum_mem
  intro τ hτ
  apply Submodule.smul_mem
  obtain ⟨hτ,hcost⟩:=Finset.mem_filter.mp hτ
  have h:=matrixPolynomial_mem_chaosSubmodule τ.toShape d m i j
  rw [properHorizontal_graphChaosDegree (hH τ hτ),hcost] at h
  exact h

theorem sum_framedSquareSlice (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) :
    (∑n∈Finset.range (S+1),framedSquareSlice H n)=H := by
  ext τ
  change (Finsupp.applyAddHom τ) (∑n∈Finset.range (S+1),framedSquareSlice H n)=H τ
  rw [map_sum]
  change (∑n∈Finset.range (S+1),framedSquareSlice H n τ)=H τ
  simp only [framedSquareSlice,Finsupp.filter_apply]
  by_cases hτ : τ∈H.support
  · have h:=hS τ hτ
    simp [Finset.mem_range,h,eq_comm]
  · simp only [Finsupp.notMem_support_iff.mp hτ,ite_self,Finset.sum_const_zero]

theorem sum_framedSquareSlice_l1 (H : FramedCombination) (S : ℕ)
    (hS : ∀τ∈H.support,τ.squares≤ S) :
    (∑n∈Finset.range (S+1),finiteCoefficientL1 (framedSquareSlice H n))=finiteCoefficientL1 H := by
  have he (n : ℕ) : finiteCoefficientL1 (framedSquareSlice H n)=
      ∑τ∈H.support,if τ.squares=n then |H τ| else 0 := by
    simp only [finiteCoefficientL1,framedSquareSlice,Finsupp.sum_filter_index,Finsupp.support_filter,
      Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  change (∑τ∈H.support,∑n∈Finset.range (S+1),if τ.squares=n then |H τ| else 0)=
    ∑τ∈H.support,|H τ|
  apply Finset.sum_congr rfl
  intro τ hτ
  have h:=hS τ hτ
  simp [Finset.mem_range,h,eq_comm]

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `framed_slice_symmetry` -/

section

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.HomogeneousSourceSlices
open Quantitative HorizontalSourceMoments ProperRecursion

/-- Selecting a homogeneous sector is exactly a bounded scalar weight on
its original framed coefficients. -/
theorem framedSquareSlice_eq_weightedSourceCombination (H : FramedCombination) (n : ℕ) :
    framedSquareSlice H n=
      weightedSourceCombination (fun τ=>if τ.squares=n then 1 else 0) H := by
  unfold framedSquareSlice weightedSourceCombination
  rw [Finsupp.filter_eq_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases h : τ.squares=n <;> simp [h]

/-- The actual degree projection retains the symmetry of an arbitrary
horizontal-space input; no membership of the reweighted formal input is used. -/
theorem evaluate_framedSquareSlice_isSymm {d m : ℕ} (v : Fin m→ Fin d→ℝ)
    (H : FramedCombination) (hH : H∈horizontalSpace) (n : ℕ) :
    (evaluateFramed v (framedSquareSlice H n)).IsSymm := by
  rw [framedSquareSlice_eq_weightedSourceCombination,evaluate_weightedSourceCombination]
  apply weightedHorizontalEvaluation_isSymm v _ ?_ H hH
  intro ν μ e
  have hs:=Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares=μ.squares at hs
  rw [hs]

end EllipsoidFitting.Graph.HomogeneousSourceSlices

end

/-! ## `leverage_probability_scales` -/

section

open scoped Classical

namespace EllipsoidFitting.Graph.LeavePairLeverageScales

theorem scale_power_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    {i j : ℕ} (hij : i ≤ j) : u ^ j ≤ u ^ i := by
  have h := pow_le_one₀ hu hu1 (n := j - i)
  calc
    _ = u ^ i * u ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
    _ ≤ u ^ i * 1 := mul_le_mul_of_nonneg_left h (pow_nonneg hu i)
    _ = _ := mul_one _

/-- The regularization may decrease very slowly: its 32nd power only
needs to dominate inverse dimension. This leaves generous tail slack. -/
theorem cubic_core_le {D u : ℝ} (hD : 1 ≤ D) (hu : 0 < u) (hu1 : u ≤ 1)
    (hscale : 1 ≤ D * u ^ 32) :
    (((D⁻¹) ^ 3 * (u⁻¹) ^ 2 * D ^ 2) ^ 8) / u ^ 8 ≤ 1 / D ^ 7 := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hp : u ^ 32 ≤ u ^ 24 := scale_power_le hu.le hu1 (by omega)
  have hs : 1 ≤ D * u ^ 24 := hscale.trans (mul_le_mul_of_nonneg_left hp hDpos.le)
  have he : (((D⁻¹) ^ 3 * (u⁻¹) ^ 2 * D ^ 2) ^ 8) / u ^ 8 =
      1 / (D ^ 8 * u ^ 24) := by field_simp
  rw [he]
  apply one_div_le_one_div_of_le (pow_pos hDpos 7)
  calc
    _ = D ^ 7 * 1 := by ring
    _ ≤ D ^ 7 * (D * u ^ 24) := mul_le_mul_of_nonneg_left hs (pow_nonneg hDpos.le 7)
    _ = _ := by ring

theorem product_quadratic_core_le {D u : ℝ} (hD : 1 ≤ D) (hu : 0 < u)
    (hscale : 1 ≤ D * u ^ 32) :
    ((D⁻¹) ^ 32 * (D ^ 2 * (u⁻¹) ^ 2) ^ 8) / u ^ 16 ≤ 1 / D ^ 15 := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have he : ((D⁻¹) ^ 32 * (D ^ 2 * (u⁻¹) ^ 2) ^ 8) / u ^ 16 =
      1 / (D ^ 16 * u ^ 32) := by field_simp
  rw [he]
  apply one_div_le_one_div_of_le (pow_pos hDpos 15)
  calc
    _ = D ^ 15 * 1 := by ring
    _ ≤ D ^ 15 * (D * u ^ 32) := mul_le_mul_of_nonneg_left hscale (pow_nonneg hDpos.le 15)
    _ = _ := by ring

noncomputable def leverageRegularization (d : ℕ) : ℝ := (d : ℝ) ^ (-1 / 64 : ℝ)

theorem leverageRegularization_conditions {d : ℕ} (hd : 1 ≤ d) :
    0 < leverageRegularization d ∧ leverageRegularization d ≤ 1 ∧
      1 ≤ (d : ℝ) * leverageRegularization d ^ 32 := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hD
  refine ⟨Real.rpow_pos_of_pos hDpos _,
    Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num), ?_⟩
  have hp : leverageRegularization d ^ 32 = (d : ℝ) ^ (-1 / 2 : ℝ) := by
    unfold leverageRegularization
    rw [← Real.rpow_mul_natCast hDpos.le]
    norm_num
  rw [hp]
  calc
    _ ≤ (d : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hD (by norm_num)
    _ = (d : ℝ) ^ ((1 : ℝ) + (-1 / 2 : ℝ)) := by norm_num
    _ = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_add hDpos _ _
    _ = _ := by rw [Real.rpow_one]

theorem leverageRegularization_dimension_cube {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ (d : ℝ) * leverageRegularization d ^ 3 := by
  obtain ⟨hu, hu1, hs⟩ := leverageRegularization_conditions hd
  exact hs.trans (mul_le_mul_of_nonneg_left
    (scale_power_le hu.le hu1 (by omega : 3 ≤ 32)) (Nat.cast_nonneg d))

end EllipsoidFitting.Graph.LeavePairLeverageScales

end

/-! ## `rh_slow_rate_envelope` -/

section

open Filter Topology Asymptotics
open scoped Classical
namespace EllipsoidFitting.Graph.PhysicalColumnLeverage
open OriginalEstimatesProof LeavePairLeverageScales

/-- The original cap budget leaves a fixed dimension-power lower bound
on the geometric RH tail. No coefficient budget is used. -/
theorem dimension_rpow_le_original_tail {d : ℕ} (hd : 1≤ d) (N Dv : ℕ)
    (hbudget : (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ)) :
    (d : ℝ)^(-1/128 : ℝ)≤ tailEnvelope (63/64) N := by
  have hd0 : (0 : ℝ)< d:=by exact_mod_cast (by omega : 0< d)
  have hN : 3*(N : ℝ)≤ Real.log (d : ℝ) := by
    simp only [rawVertexBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hbudget
    linarith [(Nat.cast_nonneg Dv : (0 : ℝ)≤ Dv)]
  have hexp : Real.exp (-3/128 : ℝ)≤63/64 := by
    rw [show (-3/128 : ℝ)=-(3/128) by ring,Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    nlinarith [Real.add_one_le_exp (3/128 : ℝ)]
  calc
    _=Real.exp (Real.log (d : ℝ)*(-1/128 : ℝ)):=Real.rpow_def_of_pos hd0 _
    _≤ Real.exp ((N : ℝ)*(-3/128 : ℝ)):=Real.exp_le_exp.mpr (by linarith)
    _=(Real.exp (-3/128 : ℝ))^N:=Real.exp_nat_mul _ _
    _≤(63/64 : ℝ)^N:=pow_le_pow_left₀ (Real.exp_pos _).le hexp N
    _≤ tailEnvelope (63/64) N:=by
      unfold tailEnvelope
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ)≤ N)
        (pow_nonneg (by norm_num : (0 : ℝ)≤63/64) N)]

/-- Any fixed polynomial loss in log d multiplying the actual RH scale
is funded by the original geometric tail, uniformly in its input cap. -/
theorem eventually_logPower_leverageRegularization_le_tail (K : ℝ) (p : ℕ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      K*(1+Real.log (d : ℝ))^p*leverageRegularization d≤ tailEnvelope (63/64) N := by
  have hsmall := (((isLittleO_log_rpow_rpow_atTop (p : ℝ)
      (by norm_num : (0 : ℝ)<1/128)).const_mul_left (|K| *2^p)).comp_tendsto
      tendsto_natCast_atTop_atTop).eventuallyLE
  have hlog : ∀ᶠ d : ℕ in atTop,(1 : ℝ)≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall,hlog,eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv hbudget
  have hd0 : (0 : ℝ)< d:=by exact_mod_cast (by omega : 0< d)
  have hlog0 : 0≤ Real.log (d : ℝ):=by linarith
  have hsp : (|K| *2^p)*(Real.log (d : ℝ))^p≤(d : ℝ)^(1/128 : ℝ) := by
    have hs' : |(|K| *2^p)*(Real.log (d : ℝ))^p|≤(d : ℝ)^(1/128 : ℝ) := by
      simpa only [Function.comp_def,Real.rpow_natCast,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hd0.le _)] using hs
    exact (le_abs_self _).trans hs'
  have hpoly : K*(1+Real.log (d : ℝ))^p≤(|K| *2^p)*(Real.log (d : ℝ))^p := by
    calc
      _≤|K| *(1+Real.log (d : ℝ))^p:=mul_le_mul_of_nonneg_right (le_abs_self K)
        (pow_nonneg (by linarith) p)
      _≤|K| *(2*Real.log (d : ℝ))^p:=mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) p) (abs_nonneg K)
      _=_:=by rw [mul_pow];ring
  calc
    _≤(d : ℝ)^(1/128 : ℝ)*(d : ℝ)^(-1/64 : ℝ):=
      mul_le_mul_of_nonneg_right (hpoly.trans hsp) (Real.rpow_nonneg hd0.le _)
    _=(d : ℝ)^(-1/128 : ℝ):=by rw [←Real.rpow_add hd0];norm_num
    _≤_:=dimension_rpow_le_original_tail hd N Dv hbudget

end EllipsoidFitting.Graph.PhysicalColumnLeverage

end

/-! ## `signed_normal_occupied_high_moment` -/

section

open Polynomial Matrix MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.MPInsertion.GaussianIBP
open GaussianPolynomialEnergy GaussianCreationMoment GaussianGraphChaos GaussianMehler
open Quantitative ProperRecursion OriginalEstimatesProof HomogeneousSourceSlices HorizontalSpaceSupport

variable {d m : ℕ}

/-- A linear contraction of the entire original matrix source, before any
coefficient is replaced by its absolute value. -/
noncomputable def tripleRowGradient (r : Fin m) :
    (Fin d × Fin d → SamplePoly d m) →ₗ[ℝ] SamplePoly d m where
  toFun K := divergencePolynomial d (rowThirdField K) (r, PUnit.unit)
  map_add' K L := by
    simp only [rowThirdField_divergence, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c K := by
    simp only [rowThirdField_divergence, Pi.smul_apply, Derivation.map_smul,
      map_smul, Finset.smul_sum, RingHom.id_apply]

noncomputable def signedNormalOccupiedPolynomial (H : FramedCombination) (r : Fin m) : SamplePoly d m :=
  ∑ τ ∈ H.support, H τ • sourceNormalOccupiedPolynomial τ r

noncomputable def signedNormalOccupiedEnergyPolynomial (H : FramedCombination) : SamplePoly d m :=
  ∑ r : Fin m, signedNormalOccupiedPolynomial H r ^ 2

noncomputable def signedNormalOccupiedSampleWeight (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Fin m → ℝ :=
  fun r => ∑ τ ∈ H.support, H τ * normalOccupiedSampleWeight τ v r

theorem framedPolynomial_as_sum (H : FramedCombination) :
    (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) =
      ∑ τ ∈ H.support, H τ • (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2) := by
  funext ij
  simp only [framedPolynomial, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]

/-- The exact occupied identity is summed linearly over the original signed
source. This retains all same-degree cancellations in the input matrix. -/
theorem signedNormalOccupied_eq_tripleRowGradient (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (r : Fin m) :
    tripleRowGradient (d := d) r
      (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2) =
      (4 : ℝ) • signedNormalOccupiedPolynomial H r := by
  rw [framedPolynomial_as_sum, map_sum]
  simp only [map_smul]
  calc
    _ = ∑ τ ∈ H.support, H τ • ((4 : ℝ) • sourceNormalOccupiedPolynomial τ r) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      congr 1
      change divergencePolynomial d
        (rowThirdField (fun ij : Fin d × Fin d => τ.toShape.matrixPolynomial d m ij.1 ij.2))
        (r, PUnit.unit) = _
      rw [rowThirdField_divergence]
      exact (normalOccupied_eq_triple_creation_gradient τ (hH τ hτ) r).symm
    _ = _ := by
      simp only [signedNormalOccupiedPolynomial, Finset.smul_sum, smul_smul, mul_comm]

theorem rowThirdField_energy_eq_signedNormalOccupied (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) :
    divergenceEnergyPolynomial d
      (rowThirdField (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)) =
      (16 : ℝ) • signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H := by
  simp only [divergenceEnergyPolynomial, Fintype.sum_prod_type, Fintype.sum_unique,
    signedNormalOccupiedEnergyPolynomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  change (tripleRowGradient r (fun ij : Fin d × Fin d => framedPolynomial d m H ij.1 ij.2)) ^ 2 = _
  rw [signedNormalOccupied_eq_tripleRowGradient H hH r]
  norm_num [_root_.smul_pow]

/-- Any genuinely homogeneous signed original source satisfies the occupied
high-moment bound in terms of its complete signed matrix, not its L1 norm. -/
theorem signedNormalOccupied_energy_moment_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, τ.DegreeFourRows) (D : ℕ)
    (hchaos : ∀ i j : Fin d, framedPolynomial d m H i j ∈ chaosSubmodule d D)
    (hd : 0 < d) (q : ℕ) :
    expectation d m (signedNormalOccupiedEnergyPolynomial H ^ q) ≤
      (128 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) ^ q *
        expectation d m ((∑ i : Fin d, ∑ j : Fin d, framedPolynomial d m H i j ^ 2) ^ q) := by
  let K : Fin d × Fin d → SamplePoly d m := fun ij => framedPolynomial d m H ij.1 ij.2
  have hh := rowTripleCreation_gradient_moment_le hd D K (fun ij => hchaos ij.1 ij.2) q
  rw [show divergenceEnergyPolynomial d (rowThirdField K) =
      (16 : ℝ) • signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H from
      rowThirdField_energy_eq_signedNormalOccupied H hH, _root_.smul_pow, map_smul] at hh
  simp only [smul_eq_mul] at hh
  have hcoef : 2048 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2 =
      16 * (128 * (q : ℝ) ^ 3 * (D + 3 : ℝ) ^ 4 / (d : ℝ) ^ 2) := by ring
  simp only [hilbertEnergyPolynomial, Fintype.sum_prod_type, K] at hh
  rw [hcoef, mul_pow, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 16 ^ q)).mp hh

theorem signedNormalOccupied_squareSlice_moment_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (n : ℕ)
    (hd : 0 < d) (q : ℕ) :
    expectation d m (signedNormalOccupiedEnergyPolynomial (framedSquareSlice H n) ^ q) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (n : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2) ^ q *
        expectation d m ((∑ i : Fin d, ∑ j : Fin d,
          framedPolynomial d m (framedSquareSlice H n) i j ^ 2) ^ q) := by
  have hrow (τ : FramedShape) (hτ : τ ∈ (framedSquareSlice H n).support) : τ.DegreeFourRows :=
    InitialWrapHermite.degreeFourRows_of_horizontalShape
      (hH τ (framedSquareSlice_support_subset H n hτ))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    signedNormalOccupied_energy_moment_le (framedSquareSlice H n) hrow (4 * n)
      (fun i j => framedPolynomial_squareSlice_mem_chaos H hH n d m i j) hd q

/-- Literal real-sample degree-slice bound, retaining the original signed
normal vector and actual signed graph matrix on both sides. -/
theorem integral_signedNormalOccupied_squareSlice_pow_le (H : FramedCombination)
    (hH : ∀ τ ∈ H.support, ProperHorizontalShape τ) (n : ℕ)
    (hd : 0 < d) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,
      (signedNormalOccupiedSampleWeight (framedSquareSlice H n) v ⬝ᵥ
        signedNormalOccupiedSampleWeight (framedSquareSlice H n) v) ^ q ∂gaussianSample d m) ≤
      (128 * (q : ℝ) ^ 3 * (4 * (n : ℝ) + 3) ^ 4 / (d : ℝ) ^ 2) ^ q *
        ∫ v : Fin m → Fin d → ℝ,
          frobInner (evaluateFramed v (framedSquareSlice H n))
            (evaluateFramed v (framedSquareSlice H n)) ^ q ∂gaussianSample d m := by
  simpa only [expectation, LinearMap.coe_mk, AddHom.coe_mk, map_pow, map_sum, map_mul,
    signedNormalOccupiedEnergyPolynomial, signedNormalOccupiedPolynomial,
    signedNormalOccupiedSampleWeight, normalOccupiedSampleWeight, dotProduct,
    MvPolynomial.smul_eval, smul_eq_mul, frobInner_eq_sum, framedPolynomial_eval, pow_two] using
    signedNormalOccupied_squareSlice_moment_le (m := m) H hH n hd q

theorem integrable_signedNormalOccupied_energy_pow (H : FramedCombination) (q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v) ^ q)
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  refine ⟨signedNormalOccupiedEnergyPolynomial (d := d) (m := m) H ^ q, fun v => ?_⟩
  simp only [signedNormalOccupiedEnergyPolynomial, signedNormalOccupiedPolynomial,
    signedNormalOccupiedSampleWeight, normalOccupiedSampleWeight, map_pow, map_sum,
    map_mul, MvPolynomial.smul_eval, dotProduct, pow_two]

end EllipsoidFitting.Graph.MPInsertion.GaussianIBP

end
