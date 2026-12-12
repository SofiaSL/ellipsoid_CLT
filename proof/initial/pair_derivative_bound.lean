import proof.assembly
import graph.vertical.normal.occupied_eventual
import graph.vertical.normal.occupied
import proof.initial.pair_derivative_family
import proof.initial.pair

/-!
# Pair derivative bound

This module collects the following parts, each in its own section:

- `source_normal_moment`
- `pair_derivative_bound`: The source-derivative half of the initial pair
-/

/-! ## `source_normal_moment` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical Quantitative
  MPInsertion.GaussianIBP VerticalLongNormalOccupied VerticalLongFiniteCoefficients
  VerticalCoarseEnvelope CompressedLiftGram MPInverse

variable {d m Dv : ℕ}

/-- The occupied-normal term in route B, transported by the actual inverse. -/
noncomputable def initialNormalSourceReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ signedNormalOccupiedSampleWeight H v)

@[simp] theorem initialNormalSourceReceiver_zero (v : Fin m → Fin d → ℝ) :
    initialNormalSourceReceiver 0 v = 0 := by
  have hn : signedNormalOccupiedSampleWeight (0 : FramedCombination) v = 0 := by
    rw [← normalSourceLinear_none]
    exact map_zero _
  simp only [initialNormalSourceReceiver, hn, Matrix.mulVec_zero, map_zero]

/-- The existing signed square-slice/Minkowski estimate, specialized to the
original source and normalized to the coordinate-moment transfer interface. -/
theorem integral_initialNormalSourceCoordinates_sixteen_le
    (hd : 0 < d) (H : FramedCombination) {A γ : ℝ}
    (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ,
      (signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v) ^ 16
        ∂gaussianSample d m) ≤
      (65536 * (Dv + 2 : ℝ) ^ 3 * (A * 4 ^ Dv)) ^ 32 / (d : ℝ) ^ 15 := by
  have hh := integral_normalSource_sixteen_le (T := 0) hd H hH.1 hH.2.1
    hA hH.2.2 hγ hγ1 hcal (by simpa only [Nat.add_zero] using hsmall) none
    (by intro r hr; cases hr)
  simp only [normalSourceLinear_none, Nat.cast_zero, add_zero] at hh
  apply hh.trans_eq
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  generalize 65536 * (Dv + 2 : ℝ) ^ 3 * (A * 4 ^ Dv) = B
  rw [div_pow]
  field_simp [hdR]

/-- Uniformity in the original source and coefficient budget is preserved;
only the fixed logarithmic degree cost enters the eventual dimension cutoff. -/
theorem eventually_initialNormalSourceCoordinates_moment_le :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ), (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 0 ≤ γ → γ ≤ 3 / 4 →
      (∫ v : Fin m → Fin d → ℝ,
        (signedNormalOccupiedSampleWeight H v ⬝ᵥ signedNormalOccupiedSampleWeight H v) ^ 16
          ∂gaussianSample d m) ≤
        (65536 * (Dv + 2 : ℝ) ^ 3 * (A * 4 ^ Dv)) ^ 32 / (d : ℝ) ^ 15 := by
  filter_upwards [eventually_normalOccupied_metadata 0 (by norm_num)]
    with d hmeta H N Dv A hH hA hbudget m γ hcal hγ hγ1
  obtain ⟨hd, hsmall, _⟩ := hmeta N Dv hbudget
  exact integral_initialNormalSourceCoordinates_sixteen_le hd H hH hA hγ hγ1 hcal
    (fixedWord_small_mono (by omega : Dv + 2 ≤ Dv + mpLongInverseCap 0 d N + 2) hsmall)

/-- Route B's normal-source remainder fits the coarse radius with any fixed
positive failure allocation, under the original MP event. The signed source
moment is unconditional, so no independence from the inverse is required. -/
theorem eventually_initialNormalSourceReceiver_coarse_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (initialNormalSourceReceiver H v)
          ((A * 4 ^ Dv) * (d : ℝ) ^ (-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ) ^ 2)) := by
  filter_upwards [eventually_initialNormalSourceCoordinates_moment_le,
    eventually_inverseLift_failure_le_of_coordinate_moment 65536 b 3 hb]
    with d hmoment htail H N Dv A γ hH hA hbudget m hcal hγ hγ1
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (initialNormalSourceReceiver H v)
          ((A * 4 ^ Dv) * (d : ℝ) ^ (-3 / 8 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨_, hbad⟩
      apply hbad
      simp only [hHz, initialNormalSourceReceiver_zero, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  have hF : 0 < A * 4 ^ Dv := mul_pos
    (lt_of_le_of_ne hA (Ne.symm hAz)) (by positivity)
  have hm := hmoment H N Dv A hH hA hbudget m γ hcal
    (by linarith only [hγ] : 0 ≤ γ) hγ1
  exact htail m N Dv (signedNormalOccupiedSampleWeight H) γ (A * 4 ^ Dv)
    hbudget hγ hγ1 hF (integrable_signedNormalOccupied_energy_pow H 16) hm

/-- The normal-source term also fits the paper's noise plus geometric tail.
For the allocation in the plan, specialize `b` to `2048`. -/
theorem eventually_initialNormalSourceReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv q : ℕ) (A γ : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 1 ≤ q →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ m : ℕ, (m : ℝ) / (d : ℝ) ^ 2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ¬QFBound (initialNormalSourceReceiver H v)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ) ^ 2)) := by
  filter_upwards [eventually_initialNormalSourceReceiver_coarse_failure_le b hb]
    with d htail H N Dv q A γ hH hA hq hbudget m hcal hγ hγ1
  have hRad : (A * 4 ^ Dv) * (d : ℝ) ^ (-3 / 8 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N := by
    apply le_trans _ (coarse_radius_le_original_noise_add_tail hA hq)
    gcongr
    norm_num
  apply (measure_mono (μ := gaussianSample d m) ?_).trans
    (htail H N Dv A γ hH hA hbudget m hcal hγ hγ1)
  rintro v ⟨hMP, hbad⟩
  exact ⟨hMP, fun hgood => hbad (hgood.mono hRad)⟩

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `pair_derivative_bound` -/

section

/-!
# The source-derivative half of the initial pair

The Pair `initialDerivativeInsertion H v` is the sum of the literal fields
`X1 = A G⁻¹ s` and `X2 = A G⁻¹ T Tᵀ G⁻¹ L(M_H)`, with `A = offdiagLift v`, `G = offdiagGram v`
and `s = sourceDerivativeInitialCoordinates H v`. This file bounds `X1` with the original gates,
the original radius `C (rawGraphNoise + (1 + RH) tailEnvelope(1/2) N)` and the failure
`1/(1024 d²)`, uniformly in the signed source `H`, its budget and `RH`.

On the MP window `G` is invertible and (`sourceDerivativeReceiver_eq`)

  `X1 = A G⁻¹ N(H) − 𝓡 Y₀ − 𝓡 R^rsc`,

with `N(H)` the occupied-normal coordinates, `Y₀` the first member of the rooted leading family
and `R^rsc` the remaining old-lift field. The three pieces are bounded by the coordinate-moment
event of `initial_source_normal_moment` (failure `1/(2048 d²)`), the rooted receiver event of
the leading family at the cap `K = initialPairCutoff d` (failure `(K+3) d^{-5} + d^{-4}`) and the
Frobenius event of the remaining field with the receiver transport (failure `d^{-5}`). The
polylogarithmic radii `(K+3)² A 16^{Dv} d^{-15/32}` fit the original radius, and the failures
add up to `1/(1024 d²)` eventually, by the scalar ledger of the Pair
(`initialPair_polylog_radius_le`, `initialPair_small_tail_le`,
`eventually_initialPair_graph_failure_le`).
-/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

open ProperRecursion OriginalEstimatesProof Quantitative VerticalLongNormalOccupied
  CompressedLiftGram

variable {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}

/-- **The source-derivative receiver estimate.** For an admissible family there is `C > 0` such
that, eventually in `d` and uniformly in the signed horizontal source `H`, its budget and `RH`,
the source-derivative field `A G⁻¹ s` of the Pair has quadratic-form radius
`C (rawGraphNoise + (1 + RH) tailEnvelope(1/2) N)` on the original source and MP gates, except
with probability `1/(1024 d²)`. -/
theorem eventually_initialSourceDerivative_receiver_failure_le (h : AdmissibleFamily ε a m γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
          (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
        ¬ QFBound (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v))
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
            (1 + RH) * tailEnvelope (1 / 2) N))} ≤
        ENNReal.ofReal (1 / (1024 * (d : ℝ) ^ 2)) := by
  refine ⟨1 + 4101 * 220003 ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_initialNormalSourceReceiver_failure_le 2048 (by norm_num),
    InitialSourceDerivative.eventually_rscLead_receiver_failure_le 21,
    InitialSourceDerivative.eventually_rscRest_frob_failure_le, h.calibrated, h.aspect_range,
    eventually_sharpenedTraceOrder ε, tendsto_log_dimension.eventually_ge_atTop 1,
    eventually_ge_atTop 1,
    BetaInsertion.eventually_initialPair_graph_failure_le 1 2048 (by norm_num) (by norm_num)]
    with d hN hLead hRest hcal hwin horder hlog hd hfail H N Dv A RH hH hA hRH hbudget
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcal' : (m d : ℝ) / (d : ℝ) ^ 2 = γ d / 2 := by rw [hcal, aspect]; ring
  have hq : 1 ≤ sharpenedTraceOrder ε d := horder.2.1
  have hDv : (Dv : ℝ) ≤ Real.log (d : ℝ) := by
    have h1 : (Dv : ℝ) ≤ (rawVertexBudget N Dv : ℝ) := by
      unfold rawVertexBudget
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact h1.trans hbudget
  set K := BetaInsertion.initialPairCutoff d with hKdef
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hK8 : 8 * Real.log (d : ℝ) ≤ K := by
    have := BetaInsertion.initialPairCutoff_lower d
    linarith
  have hK21 : (K : ℝ) ≤ 21 * Real.log (d : ℝ) := BetaInsertion.initialPairCutoff_upper hlog
  have EN := hN H N Dv (sharpenedTraceOrder ε d) A (γ d) hH hA hq hbudget (m d) hcal'
    hwin.1 hwin.2
  have EL := hLead (m d) (γ d) hcal' hwin.1 hwin.2 H Dv A hH hDv K hK8 hK21
  have ER := hRest (m d) (γ d) hcal' hwin.1 hwin.2 H Dv A hH hDv
  have hF := hfail K hK21
  set noise := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A with hnoise
  set ρ : ℝ := A * 16 ^ Dv * (d : ℝ) ^ (-15 / 32 : ℝ) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set BadN : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
    ¬QFBound (initialNormalSourceReceiver H v) (noise + tailEnvelope (1 / 16 : ℝ) N)} with hBadN
  set BadL : Set (Fin (m d) → Fin d → ℝ) := {v |
    RemainingScaffold.OffdiagWindowGood (γ d) v ∧
    ¬QFBound (JacobiKernel.offdiagReceiver v (InitialSourceDerivative.rscLeadSequence H v 0))
      (2101 * ((K : ℝ) + 3) ^ 2 * ρ)} with hBadL
  set BadR : Set (Fin (m d) → Fin d → ℝ) := {v |
    ¬frobInner (InitialSourceDerivative.rscRestField H v)
      (InitialSourceDerivative.rscRestField H v) ≤ ρ ^ 2} with hBadR
  have hrad : (noise + tailEnvelope (1 / 16 : ℝ) N) + 2101 * ((K : ℝ) + 3) ^ 2 * ρ + 2000 * ρ ≤
      (1 + 4101 * 220003 ^ 2) *
        (noise + (1 + RH) * tailEnvelope (1 / 2 : ℝ) N) := by
    have hK3 : (1 : ℝ) ≤ ((K : ℝ) + 3) ^ 2 := by
      have : (1 : ℝ) ≤ (K : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      exact one_le_pow₀ this
    have hDK : ((K : ℝ) + 3) ^ 2 ≤ ((Dv : ℝ) + K + 3) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (K : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      exact pow_le_pow_left₀ h0 (by linarith [Nat.cast_nonneg (α := ℝ) Dv]) 2
    have hpoly := BetaInsertion.initialPair_polylog_radius_le (N := N)
      (q := sharpenedTraceOrder ε d) (K := K) (p := 2) (C := 4101) (RH := RH) hd hA (by norm_num) hRH hq hDv hK21 (by norm_num)
    simp only [← hρdef, ← hnoise] at hpoly
    have htail := BetaInsertion.initialPair_small_tail_le hRH N
    have hDK1 : (1 : ℝ) ≤ ((Dv : ℝ) + K + 3) ^ 2 := hK3.trans hDK
    have e1 : 2101 * ((K : ℝ) + 3) ^ 2 * ρ ≤ 2101 * ((Dv : ℝ) + K + 3) ^ 2 * ρ := by gcongr
    have e2 : 2000 * ρ ≤ 2000 * ((Dv : ℝ) + K + 3) ^ 2 * ρ := by
      calc 2000 * ρ = 2000 * 1 * ρ := by ring
        _ ≤ 2000 * ((Dv : ℝ) + K + 3) ^ 2 * ρ := by gcongr
    linarith [hpoly, htail, e1, e2]
  have hsub : {v : Fin (m d) → Fin d → ℝ | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
      ¬ QFBound (offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v))
        ((1 + 4101 * 220003 ^ 2) * (noise + (1 + RH) * tailEnvelope (1 / 2) N))} ⊆
      BadN ∪ BadL ∪ BadR := by
    rintro v ⟨-, hMP, hbad⟩
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hnN, hnL⟩, hnR⟩ := hnot
    have hQN : QFBound (initialNormalSourceReceiver H v) (noise + tailEnvelope (1 / 16 : ℝ) N) := by
      by_contra h'
      exact hnN ⟨hMP, h'⟩
    have hQL : QFBound (JacobiKernel.offdiagReceiver v
        (InitialSourceDerivative.rscLeadSequence H v 0)) (2101 * ((K : ℝ) + 3) ^ 2 * ρ) := by
      by_contra h'
      exact hnL ⟨hMP, h'⟩
    have hQR : frobInner (InitialSourceDerivative.rscRestField H v)
        (InitialSourceDerivative.rscRestField H v) ≤ ρ ^ 2 := by
      by_contra h'
      exact hnR h'
    have hG := MPInverse.isUnit_det_of_mp_window hwin.1 hwin.2 hMP
    have hRR := JacobiKernel.qfBound_offdiagReceiver v hwin.1 hwin.2 hMP
      (InitialSourceDerivative.rscRestField_offDiag H v) hρ0 hQR
    apply hbad
    rw [InitialSourceDerivative.sourceDerivativeReceiver_eq H v hG]
    exact ((hQN.sub hQL).sub hRR).mono hrad
  have hsum : ENNReal.ofReal (1 / (2048 * (d : ℝ) ^ 2)) +
      ENNReal.ofReal (((K : ℝ) + 3) * (d : ℝ) ^ (-5 : ℝ) + (d : ℝ) ^ (-4 : ℝ)) +
      ENNReal.ofReal ((d : ℝ) ^ (-5 : ℝ)) ≤ ENNReal.ofReal (1 / (1024 * (d : ℝ) ^ 2)) := by
    have hd0 : (0 : ℝ) < d := by linarith
    have hp5 : 0 ≤ (d : ℝ) ^ (-5 : ℝ) := by positivity
    have hp4 : 0 ≤ (d : ℝ) ^ (-4 : ℝ) := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : 1 / (1024 * (d : ℝ) ^ 2) = 1 / (2048 * (d : ℝ) ^ 2) + 1 / (2048 * (d : ℝ) ^ 2) := by
      field_simp
      ring
    rw [h2]
    nlinarith [hF, hp5]
  have hu1 := measure_union_le (μ := gaussianSample d (m d)) (BadN ∪ BadL) BadR
  have hu2 := measure_union_le (μ := gaussianSample d (m d)) BadN BadL
  exact (measure_mono hsub).trans (hu1.trans ((add_le_add_left hu2 _).trans
    ((add_le_add (add_le_add EN EL) ER).trans hsum)))

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end
