import graph.fixed.cost
import graph.quadratic_spectral
import proof.progress
import graph.middle.tail_moments
import graph.vertical.failure

/-!
# Vertical

This module collects the following parts, each in its own section:

- `vertical_seed`: The raw and proper seed at a fixed quadratic degree cost
- `vertical_uniform`: A uniform raw vertical comparison throughout the calibrated aspect window
- `vertical_comparison`: A longer raw inverse cutoff for the proper vertical correction
- `vertical_fixed_cost`: The normalized long raw radius at a fixed quadratic cost
-/

/-! ## `vertical_seed` -/

section

/-! # The raw and proper seed at a fixed quadratic degree cost -/

open Filter Topology Asymptotics
open scoped BigOperators ENNReal

namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance OriginalEstimatesProof

/-- The seed and its two padded levels use linear vertex and coefficient budgets. -/
private theorem seed_linear_budgets (K : ℕ) (hk : 1 ≤ K) :
    (rawVertexBudget (K+2) 0 : ℝ) ≤ 1200*K ∧
    (pathTailVertexBudget 0 0 K : ℝ) ≤ 1200*K ∧
    0 ≤ rawCoefficientBudget (K+2) 1 ∧
    2 * rawCoefficientBudget (K+2) 1 ≤ Real.exp (1200*K) := by
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  dsimp only [rawVertexBudget, pathTailVertexBudget, rawCoefficientBudget]
  push_cast
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · positivity
  · linarith [Real.add_one_le_exp (1200*(K : ℝ))]



end EllipsoidFitting.Graph.AuxiliaryVertical

end

/-! ## `vertical_uniform` -/

section

/-! # A uniform raw vertical comparison throughout the calibrated aspect window -/

open MeasureTheory Filter Topology
namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative ProperRecursion OriginalEstimatesProof VerticalRawEvaluation

/-- A monotone family of estimates that holds eventually along every admissible
sequence holds with a single index over all admissible inputs at large dimensions.
At each dimension choose an input that fails the largest tested index. -/
theorem uniform_eventual_index {α : Type*} (W : ℕ → α → Prop) (P : ℕ → ℕ → α → Prop)
    (base : ℕ → α) (hbase : ∀ᶠ d in atTop, W d (base d))
    (hmono : ∀ {i j}, i ≤ j → ∀ d s, P i d s → P j d s)
    (halong : ∀ u : ℕ → α, (∀ᶠ d in atTop, W d (u d)) → ∃ n, ∀ᶠ d in atTop, P n d (u d)) :
    ∃ n, ∀ᶠ d in atTop, ∀ s, W d s → P n d s := by
  classical
  let bad (d n : ℕ) := ∃ s, W d s ∧ ¬ P n d s
  let highest (d : ℕ) := Nat.findGreatest (bad d) d
  let u (d : ℕ) := if hd : bad d (highest d) then Classical.choose hd else base d
  have hu : ∀ᶠ d in atTop, W d (u d) := by
    filter_upwards [hbase] with d hd
    dsimp only [u]
    split <;> rename_i h
    · exact (Classical.choose_spec h).1
    · exact hd
  obtain ⟨n, hn⟩ := halong u hu
  refine ⟨n, ?_⟩
  filter_upwards [eventually_ge_atTop n, hn] with d hnd hd s hs
  by_contra hnP
  have hb : bad d n := ⟨s, hs, hnP⟩
  have hmax : bad d (highest d) := Nat.findGreatest_spec hnd hb
  have hnmax : n ≤ highest d := Nat.le_findGreatest hnd hb
  exact (Classical.choose_spec hmax).2 (by
    simpa only [u, dite_eq_left hmax] using hmono hnmax d (u d) hd)

private def RawAt (η : ℝ) (d s : ℕ) (C r : ℝ) : Prop :=
  ∀ (H : FramedCombination) (N V : ℕ) (A RH : ℝ),
    HorizontalBudget H V A → 0 ≤ A → 0 ≤ RH → (rawVertexBudget N V : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d s {v | QFBound (evaluateFramed v H) RH ∧ ¬ QFBound
      (rawVerticalLeading v (aspect d s) N H + corrPrimal v (aspect d s) (evaluateFramed v H))
      (C * (rawGraphNoise d (sharpenedTraceOrder η d) N V A + (1 + RH) * tailEnvelope r N))} ≤
      2 * smallFailure d

private theorem RawAt.mono {η C r C' r' : ℝ} {d s : ℕ} (h : RawAt η d s C r)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hCC : C ≤ C') (hrr : r ≤ r') : RawAt η d s C' r' := by
  intro H N V A RH hH hA hRH hV
  apply le_trans (measure_mono _) (h H N V A RH hH hA hRH hV)
  rintro v ⟨hin, hbad⟩
  refine ⟨hin, fun hgood => hbad (hgood.mono ?_)⟩
  have hnoise : 0 ≤ rawGraphNoise d (sharpenedTraceOrder η d) N V A := by
    unfold rawGraphNoise
    apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (coefficientMomentFactor_nonneg _ _)
    unfold rawCoefficientBudget
    positivity
  have hC' : 0 ≤ C' := hC.trans hCC
  unfold tailEnvelope
  gcongr

end EllipsoidFitting.Graph.AuxiliaryVertical

end

/-! ## `vertical_comparison` -/

section

/-!
# A longer raw inverse cutoff for the proper vertical correction

Normalize the horizontal input before applying the raw comparison at an auxiliary cap `N`.
The proper witness keeps its original cutoff `L`. Each of the `N - L` intervening path levels
uses the finite trace bound that is linear in its absolute coefficient mass.
-/

open MeasureTheory Matrix Filter
open scoped BigOperators Classical ENNReal

namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative ProperRecursion VerticalRawEvaluation VerticalTailVariance OriginalEstimatesProof



private theorem rawBudget_unit (N : ℕ) :
    rawCoefficientBudget N ((N + 1 : ℝ)⁻¹) = 145 := by
  unfold rawCoefficientBudget
  field_simp
  ring

/-- The exact difference between the long raw and short proper vertical maps is supported
only at the intermediate lengths. -/
theorem raw_sub_proper_eq_levels {d m L N : ℕ} (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : γ ≠ 1) (hcap : L + 2 ≤ N) (H : FramedCombination) :
    rawVerticalLeading v γ N H - properVerticalLift v L H =
      ∑ l ∈ Finset.Ico (L + 1) (N + 1),
        rawPathCutMultiplier γ N l • verticalLevel v l H := by
  let level := fun l => rawPathCutMultiplier γ N l • verticalLevel v l H
  have hshort : ∑ l ∈ Finset.range (L + 1), level l = properVerticalLift v L H := by
    rw [properVerticalLift_eq_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro l hl
    dsimp only [level]
    rw [rawPathCutMultiplier_eq_one γ hγ (by have := Finset.mem_range.mp hl; omega), one_smul]
  rw [← hshort, rawVerticalLeading, LinearMap.sum_apply]
  exact (Finset.sum_Ico_eq_sub level (by omega : L + 1 ≤ N + 1)).symm

/-- Uniform radius for any path between `L` and `N`. The trace remainder is linear in
the absolute coefficient budget `A`; `B` bounds the sum of squared activation coefficients. -/
noncomputable def levelRadius (d V L : ℕ) (A B γ : ℝ) : ℝ :=
  4 * (2 * Real.sqrt (1024 * B * γ ^ L) + 2 * (3 : ℝ) ^ (3 * V) / Real.sqrt d * A)

end EllipsoidFitting.Graph.AuxiliaryVertical

end

/-! ## `vertical_fixed_cost` -/

section

/-!
# The normalized long raw radius at a fixed quadratic cost

Taking the auxiliary depth proportional to the square of the degree makes its
geometric tail absorb the coefficient mass. The remaining dimension factor
controls the full raw radius whenever the quadratic cost fits inside a fixed
fraction of log dimension.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.AuxiliaryVertical
open Quantitative OriginalEstimatesProof



/-- Two polynomial factors in the auxiliary depth fit into half of its geometric decay. -/
private theorem eventually_quadratic_prefactor_le_exp (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 2)^2 ≤ Real.exp ((t / 2) * n) := by
  have h := (((isLittleO_pow_exp_pos_mul_atTop 2 (half_pos ht)).comp_tendsto
    tendsto_natCast_atTop_atTop).const_mul_left 9).def zero_lt_one
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn' : 9 * (n : ℝ)^2 ≤ Real.exp ((t / 2) * n) := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (by positivity : 0 ≤ 9 * (n : ℝ)^2),
      Real.norm_of_nonneg (Real.exp_nonneg _), one_mul] using hn
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)+2) (show (n : ℝ)+2 ≤ 3*n by linarith) 2
  nlinarith only [hsq, hn']

private theorem unit_coefficientMomentFactor_le (V : ℕ) (q : ℝ) :
    coefficientMomentFactor 145 q V ≤ Real.exp (1307 * V) * q^2 := by
  have hbase : 3 * (145 : ℝ) ≤ Real.exp 435 := by linarith [Real.add_one_le_exp 435]
  have hpow : (3 * (145 : ℝ)) ^ (3 * V) ≤ Real.exp ((3 * V : ℕ) * (435 : ℝ)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hbase _
  have hVsq : (V : ℝ)^2 ≤ Real.exp (2 * (V : ℝ)) := by
    calc
      _ ≤ (Real.exp (V : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg V)
        (by linarith [Real.add_one_le_exp (V : ℝ)]) 2
      _ = _ := (Real.exp_nat_mul _ 2).symm
  unfold coefficientMomentFactor
  rw [mul_pow q (V : ℝ) 2]
  calc
    _ ≤ Real.exp ((3 * V : ℕ) * (435 : ℝ)) * (q^2 * Real.exp (2 * (V : ℝ))) := by gcongr
    _ = _ := by
      rw [show 1307 * (V : ℝ) = ((3 * V : ℕ) : ℝ) * 435 + 2 * V by push_cast; ring,
        Real.exp_add]
      ring







/-- The inverse cube of log dimension is bounded by the inverse cube of the
degree throughout the quadratic budget. -/
theorem log_inv_cube_isBigO_of_degree_sq_bound (K : ℕ → ℕ) (hK : Tendsto K atTop atTop)
    (hdegree : ∀ᶠ d in atTop, (K d : ℝ)^2 ≤ Real.log (d : ℝ)) :
    (fun d : ℕ => Real.log (d : ℝ)^(-(3 : ℝ))) =O[atTop]
      (fun d => (K d : ℝ)^(-(3 : ℝ))) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hK.eventually_ge_atTop 1, hdegree,
    tendsto_log_dimension.eventually_ge_atTop 0] with d hk hd hl
  have hk' : 1 ≤ (K d : ℝ) := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _)]
  apply Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by norm_num)

end EllipsoidFitting.Graph.AuxiliaryVertical

end
