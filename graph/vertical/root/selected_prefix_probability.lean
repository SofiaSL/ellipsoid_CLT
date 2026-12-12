import graph.original.estimates_budgets
import graph.vertical.signed_normal_occupied_high_moment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import graph.vertical.root.pair.selected.probability
import graph.weighted.offdiag_measurement_response

/-!
# Selected prefix probability

This module collects the following parts, each in its own section:

- `prefix_budget`
- `selected_prefix_probability`
-/

/-! ## `prefix_budget` -/

section

open Filter Topology Asymptotics
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open OriginalEstimatesProof

noncomputable def rootPrefixFundingConstant (κ : ℝ) : ℝ := |κ|+4

theorem rootPrefixFundingConstant_pos (κ : ℝ) : 0 < rootPrefixFundingConstant κ := by
  unfold rootPrefixFundingConstant
  positivity

private theorem coefficient_funds_source_prefix {N Dv q : ℕ} {A F : ℝ}
    (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hFA : F*A ≤ (rawCoefficientBudget N A)^(3*rawVertexBudget N Dv)) :
    F*(A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2) ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := by
  have hB0 : 0 ≤ rawCoefficientBudget N A := by unfold rawCoefficientBudget; positivity
  have hDv : Dv ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  have h3 : (3 : ℝ)^(3*Dv) ≤ 3^(3*rawVertexBudget N Dv) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hq : ((q : ℝ)*(Dv : ℝ))^2 ≤ ((q : ℝ)*(rawVertexBudget N Dv : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hDv) (Nat.cast_nonneg q)) 2
  calc
    _ = (3 : ℝ)^(3*Dv)*(F*A)*((q : ℝ)*(Dv : ℝ))^2 := by ring
    _ ≤ (3 : ℝ)^(3*rawVertexBudget N Dv)*(rawCoefficientBudget N A)^(3*rawVertexBudget N Dv)*
        ((q : ℝ)*(rawVertexBudget N Dv : ℝ))^2 := by
      apply mul_le_mul _ hq (sq_nonneg _) (by positivity)
      exact mul_le_mul h3 hFA (mul_nonneg hF hA) (by positivity)
    _ = _ := by unfold coefficientMomentFactor; rw [mul_pow]; ring

/-- The original padded coefficient budget has a linear A gain times
its original vertex budget.  This is what pays long prefix sums. -/
theorem rootPrefix_source_bernoulli (N Dv q : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (432*(N+1 : ℝ)*(rawVertexBudget N Dv : ℝ))*
        (A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2) ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := by
  apply coefficient_funds_source_prefix hA (by positivity)
  have hb := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ 144*(N+1 : ℝ)*A from
      (show (-2 : ℝ) ≤ 0 by norm_num).trans (by positivity)) (3*rawVertexBudget N Dv)
  have hb' : 1+(3*(rawVertexBudget N Dv : ℝ))*(144*(N+1 : ℝ)*A) ≤
      (rawCoefficientBudget N A)^(3*rawVertexBudget N Dv) := by
    simpa only [rawCoefficientBudget, Nat.cast_mul, Nat.cast_ofNat, add_comm] using hb
  nlinarith only [hb']

private theorem rootPrefix_small_degree {d : ℕ} (hd : 0 < d) {Dv N : ℕ}
    (hV : (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ)/16) :
    (3 : ℝ)^(3*Dv) ≤ (d : ℝ)^(3/8 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : (Dv : ℝ) ≤ rawVertexBudget N Dv := by
    exact_mod_cast (show Dv ≤ rawVertexBudget N Dv by unfold rawVertexBudget; omega)
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    norm_num at hh ⊢
    exact hh
  calc
    _ = (Real.exp (Real.log (3 : ℝ)))^(3*Dv) := by rw [Real.exp_log (by norm_num)]
    _ = Real.exp (((3*Dv : ℕ) : ℝ)*Real.log (3 : ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log (d : ℝ)*(3/8 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith only [hV, hD, mul_le_mul_of_nonneg_left hlog3
        (show 0 ≤ (3 : ℝ)*(Dv : ℝ) by positivity)]
    _ = _ := (Real.rpow_def_of_pos hdR _).symm

/-- A long prefix of actual selected source responses is paid at the
original N,Dv,A budget.  The statement imposes no bound on A. -/
theorem eventually_rootPrefix_source_scale_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv q T : ℕ, ∀ A : ℝ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      0 ≤ A → 1 ≤ q → (q : ℝ) ≤ (Real.log (d : ℝ))^3 →
      (T+1 : ℝ) ≤ (κ+3)*Real.log (d : ℝ) →
      (d : ℝ)^(-1/2 : ℝ)*(T+1 : ℝ)*A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2 ≤
        rootPrefixFundingConstant κ *
          (rawGraphNoise d q N Dv A + tailEnvelope (63/64) N) := by
  let K : ℝ := |κ|+3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg κ]
  have hsmall := (((isLittleO_log_rpow_rpow_atTop (9 : ℝ)
      (by norm_num : (0 : ℝ) < 1/64)).const_mul_left K).comp_tendsto
        tendsto_natCast_atTop_atTop).eventuallyLE
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall, hlog, eventually_ge_atTop (1 : ℕ)]
    with d hs hl hd N Dv q T A hbudget hA _hq hq hT
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hV7 : 7 ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  have hV : 0 ≤ (rawVertexBudget N Dv : ℝ) := Nat.cast_nonneg _
  have hDv : (Dv : ℝ) ≤ rawVertexBudget N Dv := by
    exact_mod_cast (show Dv ≤ rawVertexBudget N Dv by unfold rawVertexBudget; omega)
  have hB : 1 ≤ rawCoefficientBudget N A := by
    unfold rawCoefficientBudget
    linarith [mul_nonneg (show (0 : ℝ) ≤ 144*(N+1 : ℝ) by positivity) hA]
  have hAB : A ≤ rawCoefficientBudget N A := by
    unfold rawCoefficientBudget
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hnoise : 0 ≤ rawGraphNoise d q N Dv A := by
    unfold rawGraphNoise
    exact mul_nonneg (Real.rpow_nonneg hd0.le _) (coefficientMomentFactor_nonneg (by positivity) _)
  have htail : 0 ≤ tailEnvelope (63/64) N := by unfold tailEnvelope; positivity
  have hC : rootPrefixFundingConstant κ = K+1 := by dsimp [rootPrefixFundingConstant, K]; ring
  have hpoly : K*(Real.log (d : ℝ))^9 ≤ (d : ℝ)^(1/64 : ℝ) := by
    have hs' : |K*(Real.log (d : ℝ))^9| ≤ (d : ℝ)^(1/64 : ℝ) := by
      simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_ofNat, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hd0.le _)] using hs
    exact (le_abs_self _).trans hs'
  have hT' : (T+1 : ℝ) ≤ K*Real.log (d : ℝ) := hT.trans
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [le_abs_self κ]) hlog0)
  have hlog9 : Real.log (d : ℝ) ≤ (Real.log (d : ℝ))^9 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (by norm_num : 1 ≤ 9)
  have hTsmall : (T+1 : ℝ) ≤ (d : ℝ)^(1/64 : ℝ) := hT'.trans
    ((mul_le_mul_of_nonneg_left hlog9 hK).trans hpoly)
  let S : ℝ := A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  by_cases hlargeV : Real.log (d : ℝ)/16 ≤ (rawVertexBudget N Dv : ℝ)
  · have hTfund : (T+1 : ℝ)*S ≤ K*coefficientMomentFactor
        (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) := by
      have htV : (T+1 : ℝ) ≤ 16*K*(rawVertexBudget N Dv : ℝ) :=
        hT'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlargeV hK])
      have h432 : (16 : ℝ) ≤ 432*(N+1 : ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
      calc
        _ ≤ (16*K*(rawVertexBudget N Dv : ℝ))*S := mul_le_mul_of_nonneg_right htV hS
        _ = K*(16*(rawVertexBudget N Dv : ℝ)*S) := by ring
        _ ≤ K*((432*(N+1 : ℝ)*(rawVertexBudget N Dv : ℝ))*S) := by
          apply mul_le_mul_of_nonneg_left _ hK
          nlinarith only [mul_le_mul_of_nonneg_right h432 (mul_nonneg hV hS)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (rootPrefix_source_bernoulli N Dv q hA) hK
    have hh := mul_le_mul_of_nonneg_left hTfund (Real.rpow_nonneg hd0.le (-1/2 : ℝ))
    have hh' : (d : ℝ)^(-1/2 : ℝ)*(T+1 : ℝ)*A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2 ≤
        K*rawGraphNoise d q N Dv A := by
      simpa only [S, rawGraphNoise, mul_assoc, mul_left_comm, mul_comm] using hh
    rw [hC]
    nlinarith only [hh', hnoise, mul_nonneg (show 0 ≤ K+1 by linarith) htail]
  · by_cases hlargeA : (d : ℝ)^(1/64 : ℝ) ≤ A
    · have hTA : (T+1 : ℝ)*A ≤ (rawCoefficientBudget N A)^(3*rawVertexBudget N Dv) := by
        calc
          _ ≤ (rawCoefficientBudget N A)^2 := by
            simpa only [pow_two] using mul_le_mul ((hTsmall.trans hlargeA).trans hAB) hAB hA
              (show 0 ≤ rawCoefficientBudget N A by positivity)
          _ ≤ _ := pow_le_pow_right₀ hB (by omega)
      have hh := mul_le_mul_of_nonneg_left
        (coefficient_funds_source_prefix (q:=q) hA (show 0 ≤ (T+1 : ℝ) by positivity) hTA)
        (Real.rpow_nonneg hd0.le (-1/2 : ℝ))
      have hh' : (d : ℝ)^(-1/2 : ℝ)*(T+1 : ℝ)*A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2 ≤
          rawGraphNoise d q N Dv A := by
        simpa only [rawGraphNoise, mul_assoc] using hh
      rw [hC]
      nlinarith only [hh', mul_nonneg hK hnoise,
        mul_nonneg (show 0 ≤ K+1 by linarith) htail]
    · have hDlog : (Dv : ℝ) ≤ Real.log (d : ℝ) := hDv.trans hbudget
      have hqD : (q : ℝ)*(Dv : ℝ) ≤ (Real.log (d : ℝ))^3 * Real.log (d : ℝ) :=
        mul_le_mul hq hDlog (Nat.cast_nonneg _) (by positivity)
      have hqDT : ((q : ℝ)*(Dv : ℝ))^2*(T+1 : ℝ) ≤ K*(Real.log (d : ℝ))^9 := by
        calc
          _ ≤ ((Real.log (d : ℝ))^3 * Real.log (d : ℝ))^2 * (K*Real.log (d : ℝ)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hqD 2) hT' (by positivity) (by positivity)
          _ = _ := by ring
      have hthree := rootPrefix_small_degree (by omega : 0 < d) (le_of_not_ge hlargeV)
      have hsmallA : A ≤ (d : ℝ)^(1/64 : ℝ) := le_of_not_ge hlargeA
      have hh : (d : ℝ)^(-1/2 : ℝ)*(T+1 : ℝ)*A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2 ≤
          (d : ℝ)^(-3/32 : ℝ) := by
        calc
          _ = (d : ℝ)^(-1/2 : ℝ)*A*3^(3*Dv)*
              (((q : ℝ)*(Dv : ℝ))^2*(T+1 : ℝ)) := by ring
          _ ≤ (d : ℝ)^(-1/2 : ℝ)*(d : ℝ)^(1/64 : ℝ)*(d : ℝ)^(3/8 : ℝ)*
              (d : ℝ)^(1/64 : ℝ) := by
            gcongr
            exact hqDT.trans hpoly
          _ = _ := by rw [←Real.rpow_add hd0, ←Real.rpow_add hd0, ←Real.rpow_add hd0]; norm_num
      have ht : (d : ℝ)^(-3/32 : ℝ) ≤ tailEnvelope (63/64) N := by
        apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd)
          (by norm_num : (-3/32 : ℝ) ≤ -1/128)).trans
        exact PhysicalColumnLeverage.dimension_rpow_le_original_tail hd N Dv hbudget
      rw [hC]
      nlinarith only [hh.trans ht, mul_nonneg (show 0 ≤ K+1 by linarith) hnoise,
        mul_nonneg hK htail]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end

/-! ## `selected_prefix_probability` -/

section

open Matrix MeasureTheory Polynomial Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram
open MPInverse FixedSourceWalk FreeInterval HorizontalMPEvolution
open HorizontalSpaceSupport EllipsoidFitting.Quantitative ProperRecursion
variable {d m : ℕ}

/-- The actual prefix of triangular signed selected-sector responses. -/
noncomputable def selectedRawPrefix (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (T : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑M∈Finset.range (T+1), selectedRawCombination H a γ M v

 theorem selectedRawPrefix_isPolyFn (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (T : ℕ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => selectedRawPrefix H a γ T v i j) := by
  simp only [selectedRawPrefix, Matrix.sum_apply]
  exact IsPolyFn.sum (Finset.range (T+1)) (fun M _ => selectedRawCombination_isPolyFn H a γ M i j)

 theorem selectedRawPrefix_isSymm (H : FramedCombination) (a : Fin 3 → ℝ)
    (γ : ℝ) (T : ℕ) (v : Fin m → Fin d → ℝ) : (selectedRawPrefix H a γ T v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [selectedRawPrefix, Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun M _ => (selectedRawCombination_isSymm H a γ M v).apply i j)

/-- Each actual primitive response is summed before Markov. The prefix
loss is exactly T+1; source coefficients retain their linear A factor. -/
 theorem eventually_selectedRawPrefix_norm_moment_source (ε κ : ℝ) (hκ : 0 ≤ κ)
    (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      T ≤ mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      (∫v : Fin m → Fin d → ℝ, ‖selectedRawPrefix H a γ T v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
        (d : ℝ)*((T+1 : ℝ)*rawRootPairGaussianTraceRadius*
          ((d : ℝ)^(-1/2 : ℝ)*A*3^(3*Dv)*
            ((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2))^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_selectedRawCombination_norm_moment_source ε κ hκ a ha,
    eventually_sharpenedTraceOrder ε] with d hs ho H N Dv T A hH hA hbudget hT m γ hm hcal hγ hγ1
  let q := sharpenedTraceOrder ε d
  let R : ℝ := rawRootPairGaussianTraceRadius *
    ((d : ℝ)^(-1/2 : ℝ)*A*3^(3*Dv)*((q : ℝ)*(Dv : ℝ))^2)
  have hq : 0 < q := ho.2.1
  have hI (M : ℕ) (_hM : M ∈ Finset.range (T+1)) :
      Integrable (fun v : Fin m → Fin d → ℝ => ‖selectedRawCombination H a γ M v‖^(2*q))
        (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow _ (selectedRawCombination_isPolyFn H a γ M) _
  have hB (M : ℕ) (hM : M ∈ Finset.range (T+1)) :
      (∫v : Fin m → Fin d → ℝ, ‖selectedRawCombination H a γ M v‖^(2*q) ∂gaussianSample d m) ≤
        ((d : ℝ)*R^(2*q))*(1 : ℝ)^(2*q) := by
    have hM' : M ≤ T := by have hh := Finset.mem_range.mp hM; omega
    simpa only [one_pow, mul_one] using
      hs H N Dv M A hH hA hbudget (hM'.trans hT) m γ hm hcal hγ hγ1
  have hh := integral_norm_sum_pow_le_of_radii (Finset.range (T+1))
    (fun M v => selectedRawCombination H a γ M v) (fun _ => (1 : ℝ))
    (by omega : 0 < 2*q) (fun _ _ => zero_lt_one) hI hB
  calc
    _ ≤ ((d : ℝ)*R^(2*q))*(T+1 : ℝ)^(2*q) := by
      simpa only [selectedRawPrefix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one, q] using hh
    _ = _ := by dsimp only [R]; simp only [mul_pow]; ring

/-- The actual selected prefix has the original noise plus tail radius;
its length is funded without changing the original source budget. -/
 theorem eventually_selectedRawPrefix_norm_moment (ε κ : ℝ) (hκ : 0 ≤ κ)
    (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      T ≤ mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      (∫v : Fin m → Fin d → ℝ, ‖selectedRawPrefix H a γ T v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m) ≤
        (d : ℝ)*(rawRootPairGaussianTraceRadius*rootPrefixFundingConstant κ*
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
            tailEnvelope (63/64) N))^(2*sharpenedTraceOrder ε d) := by
  have hqBound := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_selectedRawPrefix_norm_moment_source ε κ hκ a ha,
    eventually_rootPrefix_source_scale_le κ, eventually_sharpenedTraceOrder ε, hqBound, hlog]
    with d hs hf ho hqb hl H N Dv T A hH hA hbudget hT m γ hm hcal hγ hγ1
  have hq : 1 ≤ sharpenedTraceOrder ε d := by have hh := ho.2.1; omega
  have hq' : (sharpenedTraceOrder ε d : ℝ) ≤ Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log (d : ℝ)) 3), one_mul] using hqb
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hT' : (T+1 : ℝ) ≤ (κ+3)*Real.log (d : ℝ) := by
    have hTc : (T : ℝ) ≤ mpLongInverseCap κ d N := Nat.cast_le.mpr hT
    nlinarith
  have hfund := hf N Dv (sharpenedTraceOrder ε d) T A hbudget hA hq hq' hT'
  have hr : (T+1 : ℝ)*rawRootPairGaussianTraceRadius*
      ((d : ℝ)^(-1/2 : ℝ)*A*3^(3*Dv)*((sharpenedTraceOrder ε d : ℝ)*(Dv : ℝ))^2) ≤
      rawRootPairGaussianTraceRadius*rootPrefixFundingConstant κ*
        (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A + tailEnvelope (63/64) N) := by
    convert mul_le_mul_of_nonneg_left hfund rawRootPairGaussianTraceRadius_pos.le using 1 <;> ring
  refine (hs H N Dv T A hH hA hbudget hT m γ hm hcal hγ hγ1).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  have hroot : 0 ≤ rawRootPairGaussianTraceRadius := rawRootPairGaussianTraceRadius_pos.le
  exact pow_le_pow_left₀ (by positivity) hr _

 theorem eventually_selectedPrefix_Markov_ratio (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, (d : ℝ)/4^(2*sharpenedTraceOrder ε d) ≤ 1/(64*(d : ℝ)^2) := by
  filter_upwards [eventually_sharpenedTraceOrder ε, eventually_ge_atTop (64 : ℕ)] with d ho hd
  have hd64 : (64 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm := mul_le_mul_of_nonneg_left ho.2.2.2.1
    (Nat.cast_nonneg (sharpenedTraceOrder ε d))
  have hq : 3*Real.log (d : ℝ) ≤ (sharpenedTraceOrder ε d : ℝ) := by
    nlinarith [ho.2.2.2.2, Real.log_nonneg (show (1 : ℝ) ≤ d by linarith)]
  have hb := dimension_add_one_le_two_pow (by omega : 2 ≤ d) hq
  have hpow : (d : ℝ)^4 ≤ (4 : ℝ)^(2*sharpenedTraceOrder ε d) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith : (d : ℝ) ≤ 2^sharpenedTraceOrder ε d) 4
    apply hh.trans_eq
    rw [←pow_mul, show sharpenedTraceOrder ε d*4=2*(2*sharpenedTraceOrder ε d) by omega, pow_mul]
    norm_num
  have hdim : 64*(d : ℝ)^3 ≤ (d : ℝ)^4 := by
    have hh := mul_le_mul_of_nonneg_right hd64 (pow_nonneg hd0.le 3)
    nlinarith
  apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) _)
    (by positivity : (0 : ℝ) < 64*(d : ℝ)^2)).mpr
  nlinarith

/-- A probability bound for the complete actual prefix. There is no
spectral gate, additional source bound, or forcing-identification premise. -/
 theorem eventually_selectedRawPrefix_failure_le (ε κ : ℝ) (hκ : 0 ≤ κ)
    (a : Fin 3 → ℝ) (ha : ∀k, |a k| ≤ 1) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv T : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      T ≤ mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ), 0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ →
      1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (selectedRawPrefix H a γ T v)
        ((4*rawRootPairGaussianTraceRadius*rootPrefixFundingConstant κ)*
          (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A + tailEnvelope (63/64) N))} ≤
        ENNReal.ofReal (1/(64*(d : ℝ)^2)) := by
  filter_upwards [eventually_selectedRawPrefix_norm_moment ε κ hκ a ha,
    eventually_selectedPrefix_Markov_ratio ε, eventually_sharpenedTraceOrder ε]
    with d hs hr ho H N Dv T A hH hA hbudget hT m γ hm hcal hγ hγ1
  have hnoise : 0 ≤ rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A := by
    unfold rawGraphNoise
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (coefficientMomentFactor_nonneg (by unfold rawCoefficientBudget; positivity) _)
  have htail : 0 ≤ tailEnvelope (63/64) N := by unfold tailEnvelope; positivity
  have hp := HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m → Fin d → ℝ => selectedRawPrefix H a γ T v)
    (selectedRawPrefix_isPolyFn H a γ T) (selectedRawPrefix_isSymm H a γ T)
    (show 0 < 2*sharpenedTraceOrder ε d by have hh := ho.2.1; omega)
    (mul_nonneg (mul_nonneg rawRootPairGaussianTraceRadius_pos.le
      (rootPrefixFundingConstant_pos κ).le) (add_nonneg hnoise htail))
    (hs H N Dv T A hH hA hbudget hT m γ hm hcal hγ hγ1)
  simpa only [mul_assoc] using hp.trans (ENNReal.ofReal_le_ofReal hr)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.Selected

end
