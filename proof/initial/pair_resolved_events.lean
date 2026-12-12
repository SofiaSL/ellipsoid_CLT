import proof.initial.pair_actual_assembly
import proof.initial.pair_lambda_remainder_events
import proof.initial.pair_boundary_events
import proof.initial.pair
import proof.initial.pair_beta
import proof.initial.pair_double_remainder_moment

/-!
# Pair resolved events

This module collects the following parts, each in its own section:

- `pair_resolved_assembly`: The eight actual X2 fields whose quantitative endpoints are available. The complementary mixed and leading-beta fields stay explicit in the exact identity; the resolved sum retains every sign and fini
- `pair_tail_original_events`: The actual tail and exclusion fields fit the original graph-noise radius. No new source condition is introduced by the scalar comparison.
- `pair_resolved_events`: A concrete probability bound for the eight resolved X2 components. The source budget, original radius, MP window and H2 gate are unchanged. The cutoff is fixed before the source is chosen. Six coarse 
-/

/-! ## `pair_resolved_assembly` -/

section

/-! The eight actual X2 fields whose quantitative endpoints are available.
The complementary mixed and leading-beta fields stay explicit in the exact
identity; the resolved sum retains every sign and finite-cutoff coefficient. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  RemainingScaffold.InitialInsertion

variable {d m : ℕ}

def initialX2ResolvedParts : Finset InitialX2Part :=
  {.betaRemainder, .created, .centeredDouble, .normal, .exclusion,
    .freshTail, .stemTail, .boundary}

noncomputable def initialX2ResolvedField (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  ∑ i ∈ initialX2ResolvedParts,
    initialX2Coefficient γ T i • initialX2Component H v γ T i

/-- Only the mixed and rooted leading-beta fields are left outside this sum. -/
theorem initialTrueInverseInsertion_eq_unresolved_add_resolved
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (T : ℕ) :
    initialTrueInverseInsertion H v =
      (1 - γ) • initialMixedClosureReceiver H v (T + 1) +
        initialBetaLeadingReceiver H v T + initialX2ResolvedField H v γ T := by
  rw [initialTrueInverseInsertion_eq_inverseInsertionReceiver H v hG,
    inverseInsertionReceiver_actual_decomposition H hH v hG γ T]
  simp only [initialX2ResolvedField, initialX2ResolvedParts, Finset.sum_insert,
    Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_false, not_false_eq_true, initialX2Coefficient, initialX2Component,
    one_smul, neg_one_smul]
  module

theorem qfBound_initialX2ResolvedField_of_components
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hfield : ∀ i ∈ initialX2ResolvedParts,
      QFBound (initialX2Component H v γ T i) (r i)) :
    QFBound (initialX2ResolvedField H v γ T) (∑ i ∈ initialX2ResolvedParts, r i) := by
  apply QFBound.sum initialX2ResolvedParts
  intro i hi
  simpa only [one_mul] using qfBound_smul_of_abs_le (hfield i hi) (hr i)
    (initialX2Coefficient_abs_le_one hγ0 hγ1 T i)

/-- Finite union bound for the actual resolved sum. It uses neither Gram
invertibility nor a bound on either of the two unresolved fields. -/
theorem initialX2Resolved_failure_le_sum_components
    (H : FramedCombination) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i) :
    gaussianSample d m {v | initialX2SampleGate v γ ∧
      ¬QFBound (initialX2ResolvedField H v γ T) (∑ i ∈ initialX2ResolvedParts, r i)} ≤
      ∑ i ∈ initialX2ResolvedParts, gaussianSample d m {v | initialX2SampleGate v γ ∧
        ¬QFBound (initialX2Component H v γ T i) (r i)} := by
  let E := fun i : InitialX2Part => {v : Fin m → Fin d → ℝ |
    initialX2SampleGate v γ ∧ ¬QFBound (initialX2Component H v γ T i) (r i)}
  have hs : {v : Fin m → Fin d → ℝ | initialX2SampleGate v γ ∧
      ¬QFBound (initialX2ResolvedField H v γ T) (∑ i ∈ initialX2ResolvedParts, r i)} ⊆
      ⋃ i ∈ initialX2ResolvedParts, E i := by
    rintro v ⟨hgate, hbad⟩
    by_contra hn
    apply hbad
    apply qfBound_initialX2ResolvedField_of_components H v hγ0 hγ1 T r hr
    intro i hi
    by_contra hbad_i
    exact hn (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hgate, hbad_i⟩⟩)
  exact (measure_mono hs).trans (measure_biUnion_finset_le _ _)

/-- A final pointwise bridge for the two remaining fields. It asserts no
estimate for them, and does not change any original theorem's hypotheses. -/
theorem qfBound_initialTrueInverseInsertion_of_unresolved_and_resolved
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    {rM rB rR : ℝ} (hrM : 0 ≤ rM)
    (hM : QFBound (initialMixedClosureReceiver H v (T + 1)) rM)
    (hB : QFBound (initialBetaLeadingReceiver H v T) rB)
    (hR : QFBound (initialX2ResolvedField H v γ T) rR) :
    QFBound (initialTrueInverseInsertion H v) (rM + rB + rR) := by
  rw [initialTrueInverseInsertion_eq_unresolved_add_resolved H hH v hG γ T]
  have hm : QFBound ((1 - γ) • initialMixedClosureReceiver H v (T + 1)) rM := by
    simpa only [one_mul] using qfBound_smul_of_abs_le hM hrM
      (show |1 - γ| ≤ 1 by rw [abs_of_nonneg (by linarith)]; linarith)
  exact (hm.add hB).add hR

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_tail_original_events` -/

section

/-! The actual tail and exclusion fields fit the original graph-noise radius.
No new source condition is introduced by the scalar comparison. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram ProperRecursion OriginalEstimatesProof Quantitative
  VerticalCoarseEnvelope

theorem eventually_initialFreshTailReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialFreshTailReceiver H v (initialPairCutoff d))
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialFreshTailReceiver_failure_le b hb] with d hd
  intro m γ hcal hγ0 hγ1 H N Dv q A hH hq hbudget
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hr : A * 4^Dv * (d : ℝ)^(-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans (hd m γ hcal hγ0 hγ1 H Dv A hH hDv)
  rintro v ⟨hG, hH2, hbad⟩
  exact ⟨hG, hH2, fun h => hbad (h.mono hr)⟩

theorem eventually_initialStemTailReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialStemTailReceiver H v γ (initialPairCutoff d))
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialStemTailReceiver_failure_le b hb] with d hd
  intro m γ hcal hγ0 hγ1 H N Dv q A hH hq hbudget
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hr : A * 4^Dv * (d : ℝ)^(-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans (hd m γ hcal hγ0 hγ1 H Dv A hH hDv)
  rintro v ⟨hG, hH2, hbad⟩
  exact ⟨hG, hH2, fun h => hbad (h.mono hr)⟩

theorem eventually_initialPairExclusionReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialPairExclusionReceiver H v K)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialPairExclusionReceiver_failure_le b hb] with d hd
  intro m γ hcal hγ0 hγ1 H N Dv q K A hH hq hbudget hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hr : A * 4^Dv * (d : ℝ)^(-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans (hd m γ hcal hγ0 hγ1 H Dv K A hH hDv hK)
  rintro v ⟨hG, hH2, hbad⟩
  exact ⟨hG, hH2, fun h => hbad (h.mono hr)⟩

theorem eventually_initialBoundaryDiscrepancyReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialBoundaryDiscrepancyReceiver H v γ K)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialBoundaryDiscrepancyReceiver_failure_le b hb] with d hd
  intro m γ hcal hγ0 hγ1 H N Dv q K A hH hq hbudget hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hr : A * 4^Dv * (d : ℝ)^(-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  refine (measure_mono ?_).trans (hd m γ hcal hγ0 hγ1 H Dv K A hH hDv hK)
  rintro v ⟨hG, hH2, hbad⟩
  exact ⟨hG, hH2, fun h => hbad (h.mono hr)⟩

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_resolved_events` -/

section

/-! A concrete probability bound for the eight resolved X2 components.
The source budget, original radius, MP window and H2 gate are unchanged.
The cutoff is fixed before the source is chosen. Six coarse endpoints each
use 1/(16384*d^2); the two graph endpoints share one further such fraction. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram ProperRecursion OriginalEstimatesProof Quantitative

variable {d m : ℕ}

noncomputable def initialX2CreatedRadiusConstant : ℝ := 66000000000 * 220003^5

noncomputable def initialX2ResolvedRadiusFactor : InitialX2Part → ℝ
  | .mixed | .betaLeading => 0
  | .betaRemainder => 10000
  | .created => initialX2CreatedRadiusConstant
  | _ => 1

noncomputable def initialX2ResolvedRadiusConstant : ℝ :=
  6 + 10000 + initialX2CreatedRadiusConstant

theorem initialX2ResolvedRadiusFactor_nonneg (i : InitialX2Part) :
    0 ≤ initialX2ResolvedRadiusFactor i := by
  cases i <;> simp only [initialX2ResolvedRadiusFactor, initialX2CreatedRadiusConstant] <;>
    positivity

theorem initialX2ResolvedRadiusConstant_pos : 0 < initialX2ResolvedRadiusConstant := by
  unfold initialX2ResolvedRadiusConstant initialX2CreatedRadiusConstant
  positivity

theorem initialX2Resolved_radius_sum (B : ℝ) :
    (∑ i ∈ initialX2ResolvedParts, initialX2ResolvedRadiusFactor i * B) =
      initialX2ResolvedRadiusConstant * B := by
  simp only [initialX2ResolvedParts, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, not_false_eq_true,
    initialX2ResolvedRadiusFactor, initialX2ResolvedRadiusConstant]
  ring

private theorem gated_qf_failure_mono
    {X : (Fin m → Fin d → ℝ) → Mat d} {γ r R : ℝ} {p : ℝ≥0∞} (hr : r ≤ R)
    (h : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧ ¬QFBound (X v) r} ≤ p) :
    gaussianSample d m {v | initialX2SampleGate v γ ∧ ¬QFBound (X v) R} ≤ p := by
  refine (measure_mono ?_).trans h
  rintro v ⟨⟨hMP, hH2⟩, hbad⟩
  exact ⟨hMP, hH2, fun hgood => hbad (hgood.mono hr)⟩

/-- The exact signed sum of the eight resolved fields has the original
radius with common tail ratio 1/2. No estimate for the mixed or leading-beta
field is an input, and the zero source is covered by the component endpoints. -/
theorem eventually_initialX2Resolved_original_radius_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ RH → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v | initialX2SampleGate v γ ∧
        ¬QFBound (initialX2ResolvedField H v γ (initialPairCutoff d - 1))
          (initialX2ResolvedRadiusConstant *
            (rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N))} ≤
        ENNReal.ofReal (7 / (16384 * (d : ℝ)^2)) := by
  have hlogevent : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [
    eventually_initialCenteredDoubleReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialNormalClosureReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialPairExclusionReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialFreshTailReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialStemTailReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialBoundaryDiscrepancyReceiver_original_radius_failure_le 16384 (by norm_num),
    eventually_initialBetaRemainder_qf_failure_le 21,
    eventually_signedCreated_inverseInsertionReceiver_failure_le 21,
    eventually_initialPair_graph_failure_le 2 16384 (by norm_num) (by norm_num),
    hlogevent, eventually_ge_atTop (1 : ℕ)]
    with d hdouble hnormal hexclusion hfresh hstem hboundary hbeta hcreated hledger hlog hd
  intro m γ hcal hγ0 hγ1 H N Dv q A RH hH hRH hq hbudget
  let K := initialPairCutoff d
  let T := K - 1
  let B : ℝ := rawGraphNoise d q N Dv A + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N
  let r : InitialX2Part → ℝ := fun i => initialX2ResolvedRadiusFactor i * B
  let p : InitialX2Part → ℝ := fun i => match i with
    | .mixed | .betaLeading => 0
    | .betaRemainder => 2 * (d : ℝ)^(-5 : ℝ)
    | .created => ((K : ℝ) + 6) * (d : ℝ)^(-5 : ℝ)
    | _ => 1 / (16384 * (d : ℝ)^2)
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hB : 0 ≤ B := add_nonneg (RemainingScaffold.rawGraphNoise_nonneg hA)
    (mul_nonneg (by linarith) (by unfold tailEnvelope; positivity))
  have hr : ∀ i, 0 ≤ r i := fun i =>
    mul_nonneg (initialX2ResolvedRadiusFactor_nonneg i) hB
  have hp : ∀ i, 0 ≤ p i := by intro i; cases i <;> dsimp [p] <;> positivity
  have hDv : (Dv : ℝ) ≤ Real.log d := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    linarith only [hbudget, Nat.cast_nonneg N (α := ℝ)]
  have hK : (K : ℝ) ≤ 21 * Real.log d := initialPairCutoff_upper hlog
  have hK1 : 1 ≤ K := by
    have hk := initialPairCutoff_lower d
    have hk' : (1 : ℝ) ≤ K := by dsimp [K]; linarith
    exact_mod_cast hk'
  have hTK : T + 1 = K := by dsimp [T]; omega
  have hTKle : T ≤ K := Nat.sub_le _ _
  have hT : (T : ℝ) ≤ 21 * Real.log d :=
    (by exact_mod_cast hTKle : (T : ℝ) ≤ K).trans hK
  have hK8 : 8 * Real.log (d : ℝ) ≤ K := by
    have hk := initialPairCutoff_lower d
    dsimp [K]
    linarith
  have hsmall : rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N ≤ B :=
    add_le_add_right (initialPair_small_tail_le hRH N) _
  have hbetaRadius : 10000 * (A * 16^Dv * (d : ℝ)^(-15 / 32 : ℝ)) ≤
      10000 * B := by
    simpa only [pow_zero, mul_one, B] using
      (initialPair_polylog_radius_le (N := N) (q := q) (K := K) (p := 0)
        hd hA (by norm_num : (0 : ℝ) ≤ 10000) hRH hq hDv hK (by norm_num))
  have hcreatedRadius :
      66000000000 * ((K : ℝ) + 3)^2 *
        ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ)) ≤
      initialX2CreatedRadiusConstant * B := by
    apply le_trans _ (initialPair_polylog_radius_le
      (N := N) (q := q) (K := K) (p := 5)
      hd hA (by norm_num : (0 : ℝ) ≤ 66000000000) hRH hq hDv hK (by norm_num))
    have hbase1 : (K : ℝ) + 3 ≤ Dv + K + 3 := by
      have hh : (0 : ℝ) ≤ Dv := Nat.cast_nonneg _
      linarith
    have hbase2 : (Dv + T + 3 : ℝ) ≤ Dv + K + 3 := by
      have hh : (T : ℝ) ≤ K := by exact_mod_cast hTKle
      linarith
    calc
      _ ≤ 66000000000 * (Dv + K + 3 : ℝ)^2 *
          ((A * 16^Dv * (Dv + K + 3 : ℝ)^3) * (d : ℝ)^(-15 / 32 : ℝ)) := by
        gcongr
      _ = _ := by ring
  have hprob : ∀ i ∈ initialX2ResolvedParts,
      gaussianSample d m {v | initialX2SampleGate v γ ∧
        ¬QFBound (initialX2Component H v γ T i) (r i)} ≤ ENNReal.ofReal (p i) := by
    intro i hi
    cases i with
    | mixed => simp [initialX2ResolvedParts] at hi
    | betaLeading => simp [initialX2ResolvedParts] at hi
    | betaRemainder =>
      simpa only [initialX2Component, initialBetaRemainderReceiver,
        r, initialX2ResolvedRadiusFactor, p] using gated_qf_failure_mono hbetaRadius
        (hbeta m γ hcal hγ0 hγ1 H Dv T A hH hA hDv hT)
    | created =>
      simpa only [initialX2Component, initialCreatedInsertionReceiver,
        r, initialX2ResolvedRadiusFactor, p] using gated_qf_failure_mono hcreatedRadius
        (hcreated m γ hcal hγ0 hγ1 H Dv A hH hDv T K hT hK8 hK)
    | centeredDouble =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p] using
        gated_qf_failure_mono hsmall
          (hdouble m γ hcal hγ0 hγ1 H N Dv q T A hH hq hbudget hT)
    | normal =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p, hTK] using
        gated_qf_failure_mono hsmall
          (hnormal m γ hcal hγ0 hγ1 H N Dv q K A hH hq hbudget hK)
    | exclusion =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p, hTK] using
        gated_qf_failure_mono hsmall
          (hexclusion m γ hcal hγ0 hγ1 H N Dv q K A hH hq hbudget hK)
    | freshTail =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p, hTK, K] using
        gated_qf_failure_mono hsmall (hfresh m γ hcal hγ0 hγ1 H N Dv q A hH hq hbudget)
    | stemTail =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p, hTK, K] using
        gated_qf_failure_mono hsmall (hstem m γ hcal hγ0 hγ1 H N Dv q A hH hq hbudget)
    | boundary =>
      simpa only [initialX2Component, r, initialX2ResolvedRadiusFactor, one_mul, p, hTK] using
        gated_qf_failure_mono hsmall
          (hboundary m γ hcal hγ0 hγ1 H N Dv q K A hH hq hbudget hK)
  have hpsum : (∑ i ∈ initialX2ResolvedParts, p i) =
      6 / (16384 * (d : ℝ)^2) + ((K : ℝ) + 8) * (d : ℝ)^(-5 : ℝ) := by
    simp only [initialX2ResolvedParts, Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, not_false_eq_true, p]
    ring
  have hgraph : ((K : ℝ) + 8) * (d : ℝ)^(-5 : ℝ) ≤
      1 / (16384 * (d : ℝ)^2) := by
    apply le_trans _ (hledger K hK)
    have hd5 : 0 ≤ (d : ℝ)^(-5 : ℝ) := by positivity
    have hd4 : 0 ≤ (d : ℝ)^(-4 : ℝ) := by positivity
    have hk5 : 0 ≤ (K : ℝ) * (d : ℝ)^(-5 : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hd5
    nlinarith
  have hsum : (∑ i ∈ initialX2ResolvedParts, p i) ≤ 7 / (16384 * (d : ℝ)^2) := by
    rw [hpsum]
    calc
      _ ≤ 6 / (16384 * (d : ℝ)^2) + 1 / (16384 * (d : ℝ)^2) :=
        add_le_add_right hgraph _
      _ = _ := by ring
  have he := initialX2Resolved_failure_le_sum_components (d := d) (m := m)
    H (by linarith : 0 ≤ γ) (by linarith : γ ≤ 1) T r hr
  rw [show (∑ i ∈ initialX2ResolvedParts, r i) =
      initialX2ResolvedRadiusConstant * B from initialX2Resolved_radius_sum B] at he
  change gaussianSample d m {v | initialX2SampleGate v γ ∧
    ¬QFBound (initialX2ResolvedField H v γ T) (initialX2ResolvedRadiusConstant * B)} ≤ _
  apply he.trans
  calc
    _ ≤ ∑ i ∈ initialX2ResolvedParts, ENNReal.ofReal (p i) := Finset.sum_le_sum hprob
    _ = ENNReal.ofReal (∑ i ∈ initialX2ResolvedParts, p i) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end EllipsoidFitting.Graph.BetaInsertion

end
