import proof.vertical.long_single_initial_derivative_insertion_adapter
import proof.vertical.long_single_initial_angular_adapter
import proof.beta.insertion_transport
import proof.beta.insertion_events
import proof.initial.pair_created_receiver_algebra
import proof.geometric.word_family_kernel
import proof.vertical.long_single_created
import proof.vertical.long_single_defect_response
import graph.vertical.finite.forcing_eventual
import proof.initial.pair_lambda_coordinates

/-!
# Pair double remainder moment

This module collects the following parts, each in its own section:

- `pair_interfaces`: Separate source-derivative and true-insertion estimates
- `pair_gate_removal`: Removing the auxiliary H2 gate from the actual X2 endpoint. The two explicit halves below total exactly the component allowance `1/(1024 d²)`. This probability transport is separate from the still-nee
- `pair_static_transport`: Concrete interfaces and the outer receiver transport of the pilot static. The event is still for the actual signed-created family; no family hypotheses are added to the original source contract.
- `pair_created_receiver_bound`: A deterministic bound for the created-family insertion receiver
- `pair_created_receiver_events`: The actual signed-created insertion receiver event
- `pair_double_remainder_moment`: The actual signed centered double-hit remainder in D2. Its sign is the negative of the existing native centered source; all source coefficients and finite exclusion factors are retained.
-/

/-! ## `pair_interfaces` -/

section

/-!
# Separate source-derivative and true-insertion estimates

The two literal summands of the initial pair each receive failure allowance
`1/(1024 d²)`. Their sum supplies the existing `1/(512 d²)` Pair contract.
The component predicates below are explicit proof obligations, not new axioms.
-/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

open ProperRecursion OriginalEstimatesProof Quantitative VerticalLongNormalOccupied
  CompressedLiftGram MPInsertion.GaussianIBP

variable {d n : ℕ}

/-- The actual signed source-derivative receiver, the first summand of the Pair. -/
noncomputable def initialSourceDerivativeReceiver (H : FramedCombination)
    (v : Fin n → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ sourceDerivativeInitialCoordinates H v)

/-- The actual two-sided inverse insertion, the second summand of the Pair. -/
noncomputable def initialTrueInverseInsertion (H : FramedCombination)
    (v : Fin n → Fin d → ℝ) : Mat d :=
  offdiagLift v ((offdiagGram v)⁻¹ *ᵥ
    ((traceFreeDiagonalCoordinates v * (traceFreeDiagonalCoordinates v)ᵀ) *ᵥ
      ((offdiagGram v)⁻¹ *ᵥ constraintMap v (evaluateFramed v H))))

theorem initialDerivativeInsertion_eq_add (H : FramedCombination)
    (v : Fin n → Fin d → ℝ) :
    initialDerivativeInsertion H v =
      initialSourceDerivativeReceiver H v + initialTrueInverseInsertion H v := rfl

/-- One of the two literal Pair fields, with the original source and MP gates,
source-uniform constants, and half the Pair failure allowance. -/
def InitialPairComponentEstimate
    (F : ∀ {d n : ℕ}, FramedCombination → (Fin n → Fin d → ℝ) → Mat d)
    (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
      ¬ QFBound (F H v)
        (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
          (1 + RH) * tailEnvelope r N))} ≤ ENNReal.ofReal (1 / (1024 * (d : ℝ)^2))

abbrev InitialSourceDerivativeEstimate :=
  InitialPairComponentEstimate (@initialSourceDerivativeReceiver)

abbrev InitialTrueInsertionEstimate :=
  InitialPairComponentEstimate (@initialTrueInverseInsertion)

/-- Two bounds for the actual summands imply the unchanged Pair estimate.
This is a triangle-inequality and union-bound assembly; no cancellation is assumed. -/
theorem initialDerivativeInsertionEstimate_of_components
    {ε : ℝ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {C₁ C₂ r : ℝ}
    (h₁ : InitialSourceDerivativeEstimate ε m γ C₁ r)
    (h₂ : InitialTrueInsertionEstimate ε m γ C₂ r) :
    InitialDerivativeInsertionEstimate ε m γ (C₁ + C₂) r := by
  unfold InitialDerivativeInsertionEstimate
  filter_upwards [h₁, h₂] with d h₁d h₂d H N Dv A RH hH hA hRH hbudget
  let B := rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
    (1 + RH) * tailEnvelope r N
  let Bad₁ : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
    ¬ QFBound (initialSourceDerivativeReceiver H v) (C₁ * B)}
  let Bad₂ : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
    ¬ QFBound (initialTrueInverseInsertion H v) (C₂ * B)}
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
      ¬ QFBound (initialDerivativeInsertion H v) ((C₁ + C₂) * B)} ⊆ Bad₁ ∪ Bad₂ := by
    rintro v ⟨hsource, hMP, hbad⟩
    by_cases hv₁ : QFBound (initialSourceDerivativeReceiver H v) (C₁ * B)
    · by_cases hv₂ : QFBound (initialTrueInverseInsertion H v) (C₂ * B)
      · have hp : QFBound (initialDerivativeInsertion H v) ((C₁ + C₂) * B) := by
          rw [initialDerivativeInsertion_eq_add, add_mul]
          exact hv₁.add hv₂
        exact (hbad hp).elim
      · exact Or.inr ⟨hsource, hMP, hv₂⟩
    · exact Or.inl ⟨hsource, hMP, hv₁⟩
  have hp₁ : gaussianSample d (m d) Bad₁ ≤
      ENNReal.ofReal (1 / (1024 * (d : ℝ)^2)) :=
    h₁d H N Dv A RH hH hA hRH hbudget
  have hp₂ : gaussianSample d (m d) Bad₂ ≤
      ENNReal.ofReal (1 / (1024 * (d : ℝ)^2)) :=
    h₂d H N Dv A RH hH hA hRH hbudget
  have htotal := (measure_mono (μ := gaussianSample d (m d)) hsub).trans
    ((measure_union_le Bad₁ Bad₂).trans (add_le_add hp₁ hp₂))
  have he : ENNReal.ofReal (1 / (1024 * (d : ℝ)^2)) +
      ENNReal.ofReal (1 / (1024 * (d : ℝ)^2)) =
      ENNReal.ofReal (1 / (512 * (d : ℝ)^2)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [B, he] using htotal

/-- Positive component constants at a common geometric ratio give precisely the
existential Pair input accepted by the existing radial-correction adapter. -/
theorem initialDerivativeInsertion_exists_of_components
    {ε : ℝ} {m : ℕ → ℕ} {γ : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h₁ : ∃ C : ℝ, 0 < C ∧ InitialSourceDerivativeEstimate ε m γ C r)
    (h₂ : ∃ C : ℝ, 0 < C ∧ InitialTrueInsertionEstimate ε m γ C r) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      InitialDerivativeInsertionEstimate ε m γ C r := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  exact ⟨C₁ + C₂, r, add_pos hC₁ hC₂, hr, hr1,
    initialDerivativeInsertionEstimate_of_components h₁ h₂⟩

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `pair_gate_removal` -/

section

/-! Removing the auxiliary H2 gate from the actual X2 endpoint. The two
explicit halves below total exactly the component allowance `1/(1024 d²)`.
This probability transport is separate from the still-needed gated estimate. -/

open Matrix MeasureTheory Filter
open scoped Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

open CompressedLiftGram ProperRecursion OriginalEstimatesProof Quantitative

/-- Once the concrete X2 families supply the gated estimate, the existing H2
tail removes that extra gate. No hypothesis is added to the main theorem. -/
theorem initialTrueInsertionEstimate_of_h2_gated
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) {C : ℝ}
    (hX2 : ∀ᶠ d : ℕ in atTop,
      ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      gaussianSample d (m d) {v |
        QFBound (evaluateFramed v H) RH ∧
        QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
          (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialTrueInverseInsertion H v)
          (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
            (1 + RH) * tailEnvelope (1 / 2 : ℝ) N))} ≤
        ENNReal.ofReal (1 / (2048 * (d : ℝ)^2))) :
    InitialTrueInsertionEstimate ε m γ C (1 / 2 : ℝ) := by
  unfold InitialTrueInsertionEstimate InitialPairComponentEstimate
  filter_upwards [hX2, h.calibrated, h.aspect_range,
    H2Covariance.eventually_h2Gram_norm_failure_le_fraction 2048 (by decide)]
    with d hX2d hcal hwindow hH2d H N Dv A RH hH hA hRH hbudget
  let R := C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
    (1 + RH) * tailEnvelope (1 / 2 : ℝ) N)
  let Bad : Set (Fin (m d) → Fin d → ℝ) := {v |
    QFBound (evaluateFramed v H) RH ∧
    QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
      (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
    ‖H2Covariance.h2Gram v‖ ≤ 2 ∧ ¬QFBound (initialTrueInverseInsertion H v) R}
  let BadH2 : Set (Fin (m d) → Fin d → ℝ) := {v | 2 < ‖H2Covariance.h2Gram v‖}
  have hsub : {v : Fin (m d) → Fin d → ℝ |
      QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1 + γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001 / 1000 : ℝ)) ∧
      ¬QFBound (initialTrueInverseInsertion H v) R} ⊆ Bad ∪ BadH2 := by
    rintro v ⟨hsource, hMP, hbad⟩
    by_cases hgate : ‖H2Covariance.h2Gram v‖ ≤ 2
    · exact Or.inl ⟨hsource, hMP, hgate, hbad⟩
    · exact Or.inr (lt_of_not_ge hgate)
  have hp : gaussianSample d (m d) Bad ≤
      ENNReal.ofReal (1 / (2048 * (d : ℝ)^2)) :=
    hX2d H N Dv A RH hH hA hRH hbudget
  have hcal' : 2 * ((m d : ℝ) / (d : ℝ)^2) = γ d := by
    rw [hcal, aspect]
    ring
  have h2p : gaussianSample d (m d) BadH2 ≤
      ENNReal.ofReal (1 / (2048 * (d : ℝ)^2)) :=
    hH2d (m d) (γ d) hcal' (by linarith only [hwindow.1]) hwindow.2
  have htotal := (measure_mono (μ := gaussianSample d (m d)) hsub).trans
    ((measure_union_le Bad BadH2).trans (add_le_add hp h2p))
  have he : ENNReal.ofReal (1 / (2048 * (d : ℝ)^2)) +
      ENNReal.ofReal (1 / (2048 * (d : ℝ)^2)) =
      ENNReal.ofReal (1 / (1024 * (d : ℝ)^2)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [R, he] using htotal

end EllipsoidFitting.Graph.RemainingScaffold.InitialInsertion

end

/-! ## `pair_static_transport` -/

section

/-! Concrete interfaces and the outer receiver transport of the pilot static.
The event is still for the actual signed-created family; no family hypotheses
are added to the original source contract. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  PatternExpansion RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m : ℕ}

theorem initialTrueInverseInsertion_eq_inverseInsertionReceiver
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) :
    RemainingScaffold.InitialInsertion.initialTrueInverseInsertion H v =
      inverseInsertionReceiver v (evaluateFramed v H) :=
  (inverseInsertionReceiver_eq v hG (evaluateFramed v H)).symm

theorem qfBound_inverseInsertionReceiver (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {X : Mat d}
    (hX : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : frobInner X X ≤ ρ ^ 2) :
    QFBound (inverseInsertionReceiver v X) (2000 * (8 * (2000 * ρ))) :=
  QFBound_of_frobInner_self_le (offdiagLift_isSymm v _) (by positivity)
    (frobInner_inverseInsertionReceiver_le_radius v hγ0 hγ1 hG hH2 hX hF)

/-- D3's nested receiver transports a Frobenius-small, zero-diagonal input
with a fixed constant. This is used only for the genuinely second-order fields. -/
theorem qfBound_inverseInsertionReceiver_offdiagReceiver
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {X : Mat d}
    (hX : offdiagProjection d X = X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : frobInner X X ≤ ρ ^ 2) :
    QFBound (inverseInsertionReceiver v (offdiagReceiver v X))
      (2000 * (8 * (2000 * (2000 * ρ)))) := by
  exact qfBound_inverseInsertionReceiver v hγ0 hγ1 hG hH2
    (offdiagProjection_idempotent _) (by positivity)
    (frobInner_offdiagReceiver_le v hγ0 hγ1 hG hX hF)

/-- The pilot's static already controls the actual outer-receiver contribution
appearing in rho5. Its failure remains `3*d^(-5)`; only a fixed radius factor
is paid. No receiver-remainder or double-hit claim is included here. -/
theorem eventually_signedCreated_receiverInsertion_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log d →
      ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log d → (K : ℝ) ≤ κ * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (offdiagReceiver v (traceFreeInsertion v
          (weightedSeries (familyWrap v (signedCreatedFrame H T)
            (signedCreatedCoefficient H T d m)) K)))
          (18000 * (A * 16^Dv * ((Dv : ℝ) + T + 3)^3) *
            (d : ℝ)^(-(15 / 32) : ℝ))} ≤
        ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
  filter_upwards [eventually_signedCreated_traceFreeInsertion_failure_le κ] with d hd
  intro m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  let r : ℝ := (A * 16^Dv * ((Dv : ℝ) + T + 3)^3) * (d : ℝ)^(-(15 / 32) : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  refine (measure_mono ?_).trans (hd m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK)
  rintro v ⟨hG, hH2, hbad⟩
  refine ⟨hG, hH2, ?_⟩
  intro hsmall
  apply hbad
  have hf : frobInner (traceFreeInsertion v
      (weightedSeries (familyWrap v (signedCreatedFrame H T)
        (signedCreatedCoefficient H T d m)) K))
      (traceFreeInsertion v (weightedSeries (familyWrap v (signedCreatedFrame H T)
        (signedCreatedCoefficient H T d m)) K)) ≤ (9 * r)^2 := by
    have hb : 8 * (3 * r)^2 ≤ (9 * r)^2 := by nlinarith only [sq_nonneg r]
    exact hsmall.trans (by simpa only [r, mul_assoc] using hb)
  convert qfBound_offdiagReceiver v hγ hγ1 hG
    (traceFreeInsertion_offDiag v _) (show 0 ≤ 9 * r by positivity) hf using 1; 
    dsimp [r]; ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_created_receiver_bound` -/

section

/-! # A deterministic bound for the created-family insertion receiver -/

open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel WrapTelescope

variable {d m : ℕ}

/-- The pilot insertion bound on the weighted series, together with the usual
seed/MP forcing and endpoint bounds, controls the actual `R I R` field. The
hypotheses are local event inputs, not new assumptions on either main theorem. -/
theorem qfBound_typeA_inverseInsertion
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (Y : ℕ → Mat d) (hYo : ∀ k, offdiagProjection d (Y k) = Y k)
    (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hC : frobInner (seedForcing v γ Y) (seedForcing v γ Y) ≤ ρ^2)
    (hE : ∀ k < K, frobInner (mpForcing v γ Y k) (mpForcing v γ Y k) ≤ ρ^2)
    (hT0 : frobInner (Y K) (Y K) ≤ ρ^2)
    (hT1 : frobInner (Y (K + 1)) (Y (K + 1)) ≤ ρ^2)
    (hI : frobInner (traceFreeInsertion v (weightedSeries Y K))
      (traceFreeInsertion v (weightedSeries Y K)) ≤ (9 * ρ)^2) :
    QFBound (inverseInsertionReceiver v (Y 0))
      (66000000000 * ((K : ℝ) + 3)^2 * ρ) := by
  have hunit := MPInverse.isUnit_det_of_mp_window hγ hγ1 hG
  have hγne : γ ≠ 1 := by intro hh; linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hcγ : |γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hc1 : |1 - γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hX (X : Mat d) (ho : offdiagProjection d X = X)
      (hf : frobInner X X ≤ ρ^2) :
      QFBound (inverseInsertionReceiver v X) (32000000 * ρ) := by
    convert qfBound_inverseInsertionReceiver v hγ hγ1 hG hH2 ho hρ hf using 1; ring
  have hD (X : Mat d) (ho : offdiagProjection d X = X)
      (hf : frobInner X X ≤ ρ^2) :
      QFBound (inverseInsertionReceiver v (offdiagReceiver v X))
        (64000000000 * ρ) := by
    convert qfBound_inverseInsertionReceiver_offdiagReceiver v hγ hγ1 hG hH2 ho hρ hf
      using 1; ring
  have hCo := seedForcing_offDiag v γ Y hYo
  have hEo := mpForcing_offDiag v γ Y hYo
  have hstatic : QFBound (offdiagReceiver v
      (traceFreeInsertion v (weightedSeries Y K))) (18000 * ρ) := by
    convert qfBound_offdiagReceiver v hγ hγ1 hG
      (traceFreeInsertion_offDiag v _) (show 0 ≤ 9 * ρ by positivity) hI using 1; ring
  have hDE : QFBound
      (∑ k ∈ Finset.range K, (-1 : ℝ)^(k + 1) •
        inverseInsertionReceiver v (offdiagReceiver v (mpForcing v γ Y k)))
      ((K : ℝ) * (1 * (64000000000 * ρ))) :=
    qfBound_sum_range fun k hk => qfBound_smul_of_abs_le
      (hD _ (hEo k) (hE k hk)) (by positivity) (abs_neg_one_pow (k + 1)).le
  have hDT : QFBound
      ((-1 : ℝ)^K • (inverseInsertionReceiver v (offdiagReceiver v (Y (K + 1))) +
        γ • inverseInsertionReceiver v (offdiagReceiver v (Y K))))
      (1 * (64000000000 * ρ + 1 * (64000000000 * ρ))) :=
    qfBound_smul_of_abs_le
      ((hD _ (hYo _) hT1).add (qfBound_smul_of_abs_le
        (hD _ (hYo _) hT0) (by positivity) hcγ)) (by positivity) (abs_neg_one_pow K).le
  have hDP : QFBound
      (inverseInsertionReceiver v
        (offdiagReceiver v (offdiagLiftConstraint v (alternatingSeries Y K))))
      (((K : ℝ) + 3) * (64000000000 * ρ)) := by
    rw [inverseInsertionReceiver_receiver_alternating_lift]
    convert ((hD _ hCo hC).add hDE).add hDT using 1; ring
  have hXE : QFBound
      (∑ k ∈ Finset.range K, (((k : ℝ) + 2) * (-1 : ℝ)^(k + 1)) •
        inverseInsertionReceiver v (mpForcing v γ Y k))
      ((K : ℝ) * (((K : ℝ) + 2) * (32000000 * ρ))) := by
    apply qfBound_sum_range
    intro k hk
    apply qfBound_smul_of_abs_le (hX _ (hEo k) (hE k hk)) (by positivity)
    rw [abs_mul, abs_neg_one_pow, mul_one,
      abs_of_nonneg (show 0 ≤ (k : ℝ) + 2 by positivity)]
    have hkk : (k : ℝ) ≤ K := by exact_mod_cast hk.le
    linarith
  have hXT : QFBound
      ((-1 : ℝ)^K • (((K : ℝ) + 1) • inverseInsertionReceiver v (Y (K + 1)) +
        (((K : ℝ) + 2) * γ) • inverseInsertionReceiver v (Y K)))
      (1 * (((K : ℝ) + 1) * (32000000 * ρ) +
        ((K : ℝ) + 2) * (32000000 * ρ))) := by
    apply qfBound_smul_of_abs_le _ (by positivity) (abs_neg_one_pow K).le
    apply QFBound.add
    · apply qfBound_smul_of_abs_le (hX _ (hYo _) hT1) (by positivity)
      rw [abs_of_nonneg (by positivity)]
    · apply qfBound_smul_of_abs_le (hX _ (hYo _) hT0) (by positivity)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (K : ℝ) + 2 by positivity)]
      nlinarith only [hcγ, hK0]
  rw [inverseInsertionReceiver_eq_typeA v hunit hγne Y K]
  apply ((((hstatic.neg.add
    (qfBound_smul_of_abs_le hDP (by positivity) hc1)).add (hX _ hCo hC)).add hXE).add hXT).mono
  calc
    _ = (18000 + 64000000000 * ((K : ℝ) + 3) +
        32000000 * ((K : ℝ) + 2)^2) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (K : ℝ)]) hρ

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_created_receiver_events` -/

section

/-! # The actual signed-created insertion receiver event

The pilot controls insertion on the weighted series. The existing free-family
events control its seed/MP forcings and both endpoints. All family hypotheses
are discharged from the original horizontal budget.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical Matrix.Norms.L2Operator
-- TODO(tech debt): needs the backward-compatibility defeq setting; remove once the proofs are repaired
set_option backward.isDefEq.respectTransparency false

namespace EllipsoidFitting.Graph.BetaInsertion

open BipartiteShape PatternExpansion GeometricWord GeometricWord.BranchWeighted
open HorizontalSpaceSupport ProperRecursion OriginalEstimatesProof CompressedLiftGram JacobiKernel
open VerticalLongFiniteCoefficients

/-- The pilot event is gated by the same MP/H2 assumptions as the conclusion;
the forcing and endpoint events require no sample gates. -/
theorem measure_typeA_inverseInsertion_failure_le {d m K : ℕ} {γ ρ a b : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Y : (Fin m → Fin d → ℝ) → ℕ → Mat d)
    (hoff : ∀ v k, offdiagProjection d (Y v k) = Y v k)
    (hI : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬frobInner (traceFreeInsertion v (weightedSeries (Y v) K))
        (traceFreeInsertion v (weightedSeries (Y v) K)) ≤ (9 * ρ)^2} ≤ ENNReal.ofReal a)
    (hC : gaussianSample d m {v | ¬frobInner (seedForcing v γ (Y v))
      (seedForcing v γ (Y v)) ≤ ρ^2} ≤ ENNReal.ofReal b)
    (hE : ∀ k < K, gaussianSample d m {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ^2} ≤ ENNReal.ofReal b)
    (hT0 : gaussianSample d m {v | ¬frobInner (Y v K) (Y v K) ≤ ρ^2} ≤ ENNReal.ofReal b)
    (hT1 : gaussianSample d m {v | ¬frobInner (Y v (K + 1)) (Y v (K + 1)) ≤ ρ^2} ≤
      ENNReal.ofReal b) :
    gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧ ¬QFBound (inverseInsertionReceiver v (Y v 0))
        (66000000000 * ((K : ℝ) + 3)^2 * ρ)} ≤
      ENNReal.ofReal (((K : ℝ) + 3) * b + a) := by
  refine measure_le_of_events (gaussianSample d m)
    (F := fun k => {v | ¬frobInner (mpForcing v γ (Y v) k)
      (mpForcing v γ (Y v) k) ≤ ρ^2}) ha hb ?_ hI hC hE hT0 hT1
  rintro v ⟨hG, hH2, hbad⟩ hIv hCv hEv hT0v hT1v
  have hi : frobInner (traceFreeInsertion v (weightedSeries (Y v) K))
      (traceFreeInsertion v (weightedSeries (Y v) K)) ≤ (9 * ρ)^2 := by
    by_contra hn
    exact hIv ⟨hG, hH2, hn⟩
  exact hbad (qfBound_typeA_inverseInsertion v hγ hγ1 hG hH2 (Y v) (hoff v) K hρ
    (not_not.mp hCv) (fun k hk => not_not.mp (hEv k hk))
    (not_not.mp hT0v) (not_not.mp hT1v) hi)

/-- Actual `R I R` on the signed created family. The cap lower bound is the
ordinary tail cutoff; no new condition is imposed on the source combination.
The event spends three pilot failures and K+3 forcing/endpoint failures. -/
theorem eventually_signedCreated_inverseInsertionReceiver_failure_le (κ : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 →
      1/4 ≤ γ → γ ≤ 3/4 → ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ),
      HorizontalBudget H Dv A → (Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀ T K : ℕ, (T : ℝ) ≤ κ * Real.log (d : ℝ) →
      8 * Real.log (d : ℝ) ≤ K → (K : ℝ) ≤ κ * Real.log (d : ℝ) →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (inverseInsertionReceiver v
          (familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0))
          (66000000000 * ((K : ℝ) + 3)^2 *
            ((A * 16^Dv * (Dv + T + 3 : ℝ)^3) * (d : ℝ)^(-15/32 : ℝ)))} ≤
        ENNReal.ofReal (((K : ℝ) + 6) * (d : ℝ)^(-5 : ℝ)) := by
  let F₀ : ℝ := ((12^7 * (Nat.factorial 8)^5 : ℕ) : ℝ)
  let L : ℝ := (Nat.factorial 13 : ℝ)^7
  let F : ℝ := F₀ * L
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF : 0 ≤ F := by dsimp [F, F₀]; positivity
  filter_upwards [eventually_familyWrap_seedForcing_frob_failure_le 8 6 9
      (1 + 3*κ) 3 createdMassConstant F hF,
    eventually_familyWrap_mpForcing_frob_failure_le 8 6 9
      (1 + 3*κ) 3 createdMassConstant F κ hF,
    eventually_familyWrap_frob_failure_le 8 6 9
      (1 + 3*κ) 3 createdMassConstant F κ hF,
    eventually_signedCreated_traceFreeInsertion_failure_le κ, eventually_ge_atTop (1 : ℕ)]
    with d hC hE hTail hPilot hd m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK8 hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hm : (m : ℝ) = γ/2*(d : ℝ)^2 := (div_eq_iff (pow_ne_zero 2 hd0.ne')).mp hcal
  let S : ℝ := A * 16^Dv * (Dv + T + 3 : ℝ)^3
  let ρ : ℝ := S * (d : ℝ)^(-15/32 : ℝ)
  have hρ : 0 ≤ ρ := by dsimp [ρ, S]; positivity
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    apply le_trans (measure_mono (t := ∅) ?_) (by simp)
    rintro v ⟨_, _, hbad⟩
    have hzero : familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 = 0 := by
      subst H
      simp [familyWrap, signedCreatedCoefficient]
    have hRzero : inverseInsertionReceiver v (0 : Mat d) = 0 :=
      (inverseInsertionReceiverLinearMap v).map_zero
    apply hbad
    rw [hzero, hRzero, hAz]
    simp only [zero_mul, mul_zero]
    exact QFBound.zero le_rfl
  have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
  have hS : 0 < S := by dsimp [S]; positivity
  let hp : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH.1
  let τ := signedCreatedFrame H T
  let U := signedCreatedTraversal H hp T
  let W := signedCreatedWeights H hp T
  let c := signedCreatedCoefficient H T d m
  let f := signedCreatedFactor H T
  have hmeta := signedCreatedFrame_metadata H hp T Dv hH.2.1
  have hdeg (p : SignedCreatedIndex H T) : ∀ x, activeDegree (τ p).toShape x ≤ 8 := (hmeta p).2.1
  have hidx (p : SignedCreatedIndex H T) : ∀ s t, (τ p).toShape.index s t ≤ 6 := (hmeta p).2.2.1
  have hsize (p : SignedCreatedIndex H T) :
      (((τ p).squares + ((τ p).interior + 2) : ℕ) : ℝ) ≤ (1 + 3*κ) * Real.log d + 3 := by
    have hs : (((τ p).squares + ((τ p).interior + 2) : ℕ) : ℝ) ≤ (Dv + 3*T + 3 : ℝ) := by
      exact_mod_cast (hmeta p).2.2.2
    nlinarith
  have hbase (p : SignedCreatedIndex H T) : ((W p).factor : ℝ) ≤ F₀ * f p :=
    signedCreatedWeights_factor_le H hp T p
  have hfactor (p : SignedCreatedIndex H T) (n : ℕ)
      (hn : n ≤ (W p).factor * (Nat.factorial 13)^7) : (n : ℝ) ≤ F * f p := by
    have hnR : (n : ℝ) ≤ ((W p).factor : ℝ) * L := by
      dsimp [L]
      exact_mod_cast hn
    calc (n : ℝ) ≤ ((W p).factor : ℝ) * L := hnR
      _ ≤ (F₀ * f p) * L := mul_le_mul_of_nonneg_right (hbase p) hL
      _ = F * f p := by dsimp [F]; ring
  have hfacFree : (Nat.factorial 12)^5 ≤ (Nat.factorial 13)^7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by decide : 12 ≤ 13)) 5).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hfacTail : (Nat.factorial 9)^2 ≤ (Nat.factorial 13)^7 :=
    (Nat.pow_le_pow_left (Nat.factorial_le (by decide : 9 ≤ 13)) 2).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos _) (by decide))
  have hWF (p : SignedCreatedIndex H T) (j : FreeTerm (τ p)) :
      (((W p).freeTerm (hdeg p) j).factor : ℝ) ≤ F * f p :=
    hfactor p _ (((W p).factor_freeTerm_le (hdeg p) j).trans
      (Nat.mul_le_mul_left _ hfacFree))
  have hWW (p : SignedCreatedIndex H T) (k : ℕ) (j : WrapTerm (τ p) k) :
      (((W p).wrapTerm (hdeg p) k j).factor : ℝ) ≤ F * f p :=
    hfactor p _ ((W p).factor_wrapTerm_le (hdeg p) k j)
  have hWO (p : SignedCreatedIndex H T) (k : ℕ) (b : Bool) :
      (((W p).orientedStem (hdeg p) k b).factor : ℝ) ≤ F * f p :=
    hfactor p _ (((W p).factor_orientedStem_le (hdeg p) k b).trans
      (Nat.mul_le_mul_left _ hfacTail))
  have hroots := signedCreatedTraversal_roots_card_le H hp T
  have hf (p : SignedCreatedIndex H T) : 0 ≤ f p := by dsimp [f, signedCreatedFactor]; positivity
  have hmass : (∑ p, |c p| * (shapeWeight d γ (τ p).toShape * f p)) ≤
      S * (createdMassConstant * (d : ℝ)^(-1/2 : ℝ)) := by
    simpa only [S, neg_div] using signedCreated_mass_le H Dv T A hH hA hd1 hm
      (by linarith : 0 < γ) (by linarith : γ ≤ 1)
  have hfree := signedCreatedFrame_free H T
    (fun τ hτ j => FramedShape.admissible_stem j (hp τ hτ).admissible)
    (fun τ hτ => InitialRootedWick.horizontal_source_regularColumns (hp τ hτ))
  have hseed := hC m γ hcal hγ hγ1 τ U (fun p => (W p).freeTerm (hdeg p)) c f S hS
    (fun p => (hmeta p).1) hfree
    (fun p π b hv hnd => signedCreatedFrame_all_pattern_admissible H hp T p 0 π b hv hnd)
    hdeg hidx hsize hWF hroots hf hmass
  have hforcing (k : ℕ) (hk : k < K) := hE m γ hcal hγ hγ1 K hK k hk τ U
    (fun p => (W p).wrapTerm (hdeg p) k) c f S hS (fun p => (hmeta p).1)
    (fun p π b hv hnd => signedCreatedFrame_all_pattern_admissible H hp T p (k+1) π b hv hnd)
    hdeg hidx hsize (fun p => hWW p k) hroots hf hmass
  have htail0 := hTail m γ hcal hγ hγ1 K hK8 (by linarith) τ U
    (fun p => (W p).orientedStem (hdeg p) K) c f S hS
    (fun p => (hmeta p).1) hdeg hidx hsize (fun p => hWO p K) hroots hf hmass
  have htail1 := hTail m γ hcal hγ hγ1 (K+1) (by push_cast; linarith) (by push_cast; linarith) τ U
    (fun p => (W p).orientedStem (hdeg p) (K+1)) c f S hS
    (fun p => (hmeta p).1) hdeg hidx hsize (fun p => hWO p (K+1)) hroots hf hmass
  have hinsertion : gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001/1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬frobInner (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K))
        (traceFreeInsertion v (weightedSeries (familyWrap v τ c) K)) ≤ (9 * ρ)^2} ≤
      ENNReal.ofReal (3 * (d : ℝ)^(-5 : ℝ)) := by
    refine (measure_mono ?_).trans (hPilot m γ hcal hγ hγ1 H Dv A hH hDv T K hT hK)
    rintro v ⟨hG, hH2, hbad⟩
    refine ⟨hG, hH2, ?_⟩
    intro hsmall
    apply hbad
    have hr : 8 * (3 * ρ)^2 ≤ (9 * ρ)^2 := by nlinarith only [sq_nonneg ρ]
    exact hsmall.trans (by simpa only [ρ, S, mul_assoc, neg_div] using hr)
  have hmain := measure_typeA_inverseInsertion_failure_le hγ hγ1 hρ
    (show 0 ≤ 3 * (d : ℝ)^(-5 : ℝ) by positivity) (show 0 ≤ (d : ℝ)^(-5 : ℝ) by positivity)
    (fun v => familyWrap v τ c) (fun v => familyWrap_offDiag v τ c)
    hinsertion hseed hforcing htail0 htail1
  convert hmain using 1
  congr 1
  ring

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_double_remainder_moment` -/

section

/-! The actual signed centered double-hit remainder in D2. Its sign is the
negative of the existing native centered source; all source coefficients and
finite exclusion factors are retained. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical HorizontalSpaceSupport HomogeneousSourceSlices
  VerticalLongNormalOccupied FreshBoundaryCovariance UsedBoundaryMoments
  GaussianPolynomialEnergy GaussianMehler MPInsertion.GaussianIBP
  RemainingScaffold.VerticalLong RemainingScaffold.VerticalLong.DoubleHit VerticalLongFiniteCoefficients

variable {d m Dv : ℕ}

def initialDoubleSourceDepth : ℕ → Option ℕ
  | 0 => none
  | j + 1 => some j

theorem sourceShape_initialDoubleSourceDepth (j : ℕ) (τ : FramedShape) :
    sourceShape (initialDoubleSourceDepth j) τ = FramedShape.stem j τ := by
  cases j with
  | zero => rfl
  | succ j => exact (VerticalLongNormalOccupied.root_stem_succ τ j).symm

/-- The literal remainder `sum (-1)^j H_tau (B-F_D)(stem_j tau)`. -/
noncomputable def initialCenteredDoubleRemainder (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  ∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j •
    (∑ τ ∈ H.support, H τ • (boundaryPairLeadingMatrix (FramedShape.stem j τ) v -
      freshDoubleCollision (FramedShape.stem j τ) v))

theorem initialCenteredDoubleRemainder_eq_centeredSource
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (T : ℕ) :
    initialCenteredDoubleRemainder H v T =
      -(∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j •
        centeredSourceLinear v (initialDoubleSourceDepth j) H) := by
  simp only [initialCenteredDoubleRemainder, centeredSourceLinear,
    Finsupp.linearCombination_apply, Finsupp.sum, sourceShape_initialDoubleSourceDepth,
    nativeCenteredSource, neg_sub, ← smul_neg, ← Finset.sum_neg_distrib]

@[simp] theorem initialCenteredDoubleRemainder_zero (v : Fin m → Fin d → ℝ) (T : ℕ) :
    initialCenteredDoubleRemainder 0 v T = 0 := by
  simp only [initialCenteredDoubleRemainder, Finsupp.support_zero, Finset.sum_empty,
    smul_zero, Finset.sum_const_zero]

theorem initialCenteredDoubleRemainder_offDiag (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) :
    offdiagProjection d (initialCenteredDoubleRemainder H v T) =
      initialCenteredDoubleRemainder H v T := by
  apply offdiagProjection_eq_self_of_diag_zero _
  intro a
  rw [initialCenteredDoubleRemainder_eq_centeredSource]
  simp only [centeredSourceLinear, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, nativeCenteredSource_diag,
    smul_zero, Finset.sum_const_zero, neg_zero]

theorem initialCenteredDoubleRemainder_isPolyFn (H : FramedCombination) (T : ℕ)
    (a b : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => initialCenteredDoubleRemainder H v T a b) := by
  simp only [initialCenteredDoubleRemainder_eq_centeredSource, Matrix.neg_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [neg_one_mul] using
    (IsPolyFn.sum (Finset.range (T + 1)) (fun j _ =>
      (centeredSourceLinear_entry_isPolyFn H (initialDoubleSourceDepth j) a b).smul
        ((-1 : ℝ)^j))).smul (-1 : ℝ)

theorem initialCenteredDoubleRemainder_frob_integrable (H : FramedCombination) (T : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => frobInner (initialCenteredDoubleRemainder H v T)
      (initialCenteredDoubleRemainder H v T)^16) (gaussianSample d m) :=
  frob_pow_integrable _ (initialCenteredDoubleRemainder_isPolyFn H T) 16

private theorem sign_frob (j : ℕ) (X : Mat d) :
    frobInner ((-1 : ℝ)^j • X) ((-1 : ℝ)^j • X) = frobInner X X := by
  have hs : ((-1 : ℝ)^j)^2 = 1 := by rw [← sq_abs, abs_neg_one_pow]; norm_num
  rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left]
  calc
    _ = ((-1 : ℝ)^j)^2 * frobInner X X := by ring
    _ = _ := by rw [hs, one_mul]

/-- The existing all-depth centered-source moment controls the exact signed
finite sum. Its source exponential remains `4^Dv`; the cap costs one factor. -/
theorem integral_initialCenteredDoubleRemainder_sixteen_le
    (hd : 0 < d) (H : FramedCombination) (T : ℕ) {A γ : ℝ}
    (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + T + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ,
      frobInner (initialCenteredDoubleRemainder H v T)
        (initialCenteredDoubleRemainder H v T)^16 ∂gaussianSample d m) ≤
      (((T : ℝ) + 1) * (2 : ℝ)^144 * (Dv + T + 2 : ℝ)^15 * (A * 4^Dv))^32 /
        (d : ℝ)^15 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    have he := (div_eq_iff (ne_of_gt (sq_pos_of_pos hdR))).mp hcal
    calc
      (m : ℝ) = (γ / 2) * (d : ℝ)^2 := he
      _ ≤ 1 * (d : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hγ1]) (sq_nonneg _)
      _ = _ := one_mul _
  let R : ℝ := (2 : ℝ)^144 * (Dv + T + 2 : ℝ)^15 * (A * 4^Dv) / d
  let w : Fin (T + 1) → (Fin m → Fin d → ℝ) → (Fin d × Fin d) → ℝ :=
    fun j v ij => ((-1 : ℝ)^j.val • centeredSourceLinear v (initialDoubleSourceDepth j.val) H) ij.1 ij.2
  have hflat (j : Fin (T + 1)) (v : Fin m → Fin d → ℝ) :
      (∑ ij, (w j v ij)^2) = frobInner
        (centeredSourceLinear v (initialDoubleSourceDepth j.val) H)
        (centeredSourceLinear v (initialDoubleSourceDepth j.val) H) := by
    calc
      _ = frobInner ((-1 : ℝ)^j.val • centeredSourceLinear v (initialDoubleSourceDepth j.val) H)
          ((-1 : ℝ)^j.val • centeredSourceLinear v (initialDoubleSourceDepth j.val) H) := by
        simp only [w, Fintype.sum_prod_type, frobInner_eq_sum, pow_two]
      _ = _ := sign_frob _ _
  have hi (j : Fin (T + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (T + 1)))) :
      Integrable (fun v : Fin m → Fin d → ℝ => (∑ ij, (w j v ij)^2)^16)
        (gaussianSample d m) := by
    simpa only [hflat] using
      centeredSourceLinear_integrable (d := d) (m := m) H (initialDoubleSourceDepth j.val)
  have hMom (j : Fin (T + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (T + 1)))) :
      (∫ v : Fin m → Fin d → ℝ, (∑ ij, (w j v ij)^2)^16 ∂gaussianSample d m) ≤
        (d : ℝ)^17 * R^32 := by
    have hdepth : ∀ r, initialDoubleSourceDepth j.val = some r → r ≤ T := by
      intro r hr
      cases hj : j.val with
      | zero => simp only [hj, initialDoubleSourceDepth] at hr; cases hr
      | succ n =>
        simp only [hj, initialDoubleSourceDepth, Option.some.injEq] at hr
        have hjT := j.isLt
        omega
    have hh := integral_centeredSource_sixteen_of_support_le hd hm H
      (horizontalSpace_support hH.1)
      (fun n v => evaluate_framedSquareSlice_isSymm v H hH.1 n) hH.2.1 hA hH.2.2
      hγ0 hγ1 hcal hsmall (initialDoubleSourceDepth j.val) hdepth
    simpa only [hflat, R] using hh
  have hh := integral_hilbert_sum_sixteen_le (gaussianSample d m)
    (Finset.univ : Finset (Fin (T + 1))) w ((d : ℝ)^17) R hi hMom
  have hh' : (∫ v : Fin m → Fin d → ℝ,
      frobInner (∑ j : Fin (T + 1), (-1 : ℝ)^j.val •
        centeredSourceLinear v (initialDoubleSourceDepth j.val) H)
        (∑ j : Fin (T + 1), (-1 : ℝ)^j.val •
          centeredSourceLinear v (initialDoubleSourceDepth j.val) H)^16 ∂gaussianSample d m) ≤
      (d : ℝ)^17 * (((T : ℝ) + 1) * R)^32 := by
    simpa only [w, Matrix.sum_apply, Fintype.sum_prod_type, frobInner_eq_sum, pow_two,
      Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hh
  simp_rw [initialCenteredDoubleRemainder_eq_centeredSource, frob_neg_self,
    ← Fin.sum_univ_eq_sum_range]
  apply hh'.trans_eq
  dsimp only [R]
  rw [← mul_div_assoc, div_pow]
  field_simp [hdR.ne']

end EllipsoidFitting.Graph.BetaInsertion

end
