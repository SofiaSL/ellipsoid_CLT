import proof.initial.pair_double_remainder_moment
import graph.vertical.tail_variance
import graph.vertical.finite.forcing_eventual
import proof.initial.pair_lambda_coordinates
import proof.initial.pair
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import proof.initial.pair_stem_gate

/-!
# Pair boundary events

This module collects the following parts, each in its own section:

- `pair_double_remainder_events`: The actual signed D2 centered double-hit remainder under the inverse insertion. The only new loss is a fixed constant and a polynomial in the logarithmic source/cap bounds. All original source paramet
- `pair_fresh_tail_events`: The literal final fresh vector in D3, under its complete receiver. The scalar cutoff estimate below is additive: the verified cutoff module is left unchanged.
- `pair_boundary_events`: The exact D2 discrepancy, including the finite occupied-row correction. Weights are applied to the signed source before its moment is bounded.
-/

/-! ## `pair_double_remainder_events` -/

section

/-! The actual signed D2 centered double-hit remainder under the inverse insertion.
The only new loss is a fixed constant and a polynomial in the logarithmic
source/cap bounds. All original source parameters follow the dimension cutoff. -/

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof Quantitative
  OriginalEstimatesProof.CorePhysical VerticalLongNormalOccupied VerticalCoarseEnvelope
  VerticalLongFiniteCoefficients

variable {d m Dv : ℕ}

noncomputable def initialCenteredDoubleReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  inverseInsertionReceiver v (initialCenteredDoubleRemainder H v K)

@[simp] theorem initialCenteredDoubleReceiver_zero (v : Fin m → Fin d → ℝ) (K : ℕ) :
    initialCenteredDoubleReceiver 0 v K = 0 := by
  rw [initialCenteredDoubleReceiver, initialCenteredDoubleRemainder_zero, inverseInsertionReceiver_zero]

private def doubleRemainderTransport : ℝ := 2000 * (8 * 2000)

private theorem doubleRemainderTransport_pos : 0 < doubleRemainderTransport := by
  unfold doubleRemainderTransport
  positivity

/-- The fixed word condition and the complete Markov numerator follow from
`Dv≤ log d`, `K≤21log d`, uniformly in the source and its coefficient budget. -/
private theorem eventually_doubleRemainder_metadata (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ Dv K : ℕ,
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      0 < d ∧
      (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      b * (doubleRemainderTransport * (((K : ℝ) + 1) * (2 : ℝ)^144 * (Dv + K + 2 : ℝ)^15))^32 ≤
        (d : ℝ) := by
  let G : ℝ := 8 * (500 * (32 * 24 + 1))^300
  let C : ℝ := doubleRemainderTransport * 22 * (2 : ℝ)^144 * 24^15
  have hg := (((Real.isLittleO_pow_log_id_atTop (n := 300)).const_mul_left G).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hn := (((Real.isLittleO_pow_log_id_atTop (n := 512)).const_mul_left (b * C^32)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hg, hn, hl, eventually_ge_atTop (1 : ℕ)] with d hg hn hl hd Dv K hDv hK
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hg' : G * Real.log (d : ℝ)^300 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hg)
  have hn' : (b * C^32) * Real.log (d : ℝ)^512 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hn)
  have hW : (Dv + K + 2 : ℝ) ≤ 24 * Real.log (d : ℝ) := by linarith
  have hK1 : (K + 1 : ℝ) ≤ 22 * Real.log (d : ℝ) := by linarith
  have hR : (32 * (Dv + K + 2) + 1 : ℝ) ≤ (32 * 24 + 1) * Real.log (d : ℝ) := by
    linarith
  have hbase : 4 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ) ≤
      G * Real.log (d : ℝ)^300 := by
    unfold fixedWordCoreBase
    push_cast
    rw [← mul_assoc]
    norm_num1
    calc
      _ ≤ 8 * (500 * ((32 * 24 + 1) * Real.log (d : ℝ)))^300 := by gcongr
      _ = _ := by
        rw [show 500 * ((32 * 24 + 1) * Real.log (d : ℝ)) =
          (500 * (32 * 24 + 1)) * Real.log (d : ℝ) by ring, mul_pow]
        dsimp [G]
        ring
  have hsmall : (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2 := by
    apply (div_le_iff₀ hdR).mpr
    linarith only [hbase.trans hg']
  have hcost : doubleRemainderTransport * (((K : ℝ) + 1) * (2 : ℝ)^144 * (Dv + K + 2 : ℝ)^15) ≤
      C * Real.log (d : ℝ)^16 := by
    calc
      _ ≤ doubleRemainderTransport * ((22 * Real.log (d : ℝ)) * (2 : ℝ)^144 *
          (24 * Real.log (d : ℝ))^15) := by
        have := doubleRemainderTransport_pos.le
        gcongr
      _ = _ := by dsimp [C]; ring
  refine ⟨by omega, hsmall, ?_⟩
  have hcost0 : 0 ≤ doubleRemainderTransport *
      (((K : ℝ) + 1) * (2 : ℝ)^144 * (Dv + K + 2 : ℝ)^15) := by
    have := doubleRemainderTransport_pos.le
    positivity
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcost0 hcost 32) hb.le
  apply hp.trans
  convert hn' using 1
  rw [mul_pow, ← pow_mul]
  ring

/-- Markov at the original `A*4^Dv` source scale, after the full actual
centered-double receiver. The inverse and coordinates need not be independent. -/
private theorem initialCenteredDoubleReceiver_failure_le_of_metadata
    (hd : 0 < d) (H : FramedCombination) (K : ℕ) {A γ b : ℝ}
    (hH : HorizontalBudget H Dv A) (hA : 0 < A) (hb : 0 < b)
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2)
    (hnumeric : b * (doubleRemainderTransport *
      (((K : ℝ) + 1) * (2 : ℝ)^144 * (Dv + K + 2 : ℝ)^15))^32 ≤ (d : ℝ)) :
    gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬QFBound (initialCenteredDoubleReceiver H v K)
        ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
      ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let F : ℝ := A * 4^Dv
  let C : ℝ := ((K : ℝ) + 1) * (2 : ℝ)^144 * (Dv + K + 2 : ℝ)^15
  let R : ℝ := F * (d : ℝ)^(-3 / 8 : ℝ) / doubleRemainderTransport
  have hF : 0 < F := by dsimp [F]; positivity
  have hL := doubleRemainderTransport_pos
  have hR : 0 < R := by dsimp [R]; positivity
  have hi := (initialCenteredDoubleRemainder_frob_integrable (d := d) (m := m) H K).div_const (R^32)
  have hm : (∫ v : Fin m → Fin d → ℝ,
      (frobInner (initialCenteredDoubleRemainder H v K) (initialCenteredDoubleRemainder H v K))^16
        ∂gaussianSample d m) ≤ (C * F)^32 / (d : ℝ)^15 := by
    simpa only [C, F, mul_assoc] using integral_initialCenteredDoubleRemainder_sixteen_le
      hd H K hH hA.le (by linarith only [hγ0] : 0 ≤ γ) hγ1 hcal hsmall
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialCenteredDoubleReceiver H v K) (F * (d : ℝ)^(-3 / 8 : ℝ))) :
      1 ≤ (frobInner (initialCenteredDoubleRemainder H v K)
        (initialCenteredDoubleRemainder H v K))^16 / R^32 := by
    have hlarge : R^2 < frobInner (initialCenteredDoubleRemainder H v K)
        (initialCenteredDoubleRemainder H v K) := by
      by_contra hn
      have he := qfBound_inverseInsertionReceiver v hγ0 hγ1 hv.1 hv.2.1
        (initialCenteredDoubleRemainder_offDiag H v K) hR.le (le_of_not_gt hn)
      apply hv.2.2
      have hrad : doubleRemainderTransport * R = F * (d : ℝ)^(-3 / 8 : ℝ) := by
        dsimp only [R]
        field_simp [hL.ne']
      rw [← hrad]
      simpa only [initialCenteredDoubleReceiver, doubleRemainderTransport, mul_assoc] using he
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ← pow_mul] using
      pow_le_pow_left₀ (sq_nonneg R) hlarge.le 16
  have hmeasure := hi.measure_le_integral (s := {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialCenteredDoubleReceiver H v K) (F * (d : ℝ)^(-3 / 8 : ℝ))})
    (Filter.Eventually.of_forall (fun v => div_nonneg
      (pow_nonneg (frobInner_self_nonneg _) 16) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hm (pow_nonneg hR.le 32)).trans
  have he : ((C * F)^32 / (d : ℝ)^15) / R^32 =
      (doubleRemainderTransport * C)^32 / (d : ℝ)^3 := by
    have hp : ((d : ℝ)^(-3 / 8 : ℝ))^32 = ((d : ℝ)^12)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdR.le]
      norm_num only [show (-3 / 8 : ℝ) * (32 : ℕ) = -(12 : ℕ) by norm_num]
      simp only [Real.rpow_neg hdR.le, Real.rpow_ofNat]
    dsimp only [R]
    simp only [div_pow, mul_pow, hp]
    field_simp [hF.ne', hdR.ne', hL.ne']

  rw [he]
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hb (sq_pos_of_pos hdR))).mpr
  have hh := mul_le_mul_of_nonneg_right hnumeric (sq_nonneg (d : ℝ))
  rw [show (d : ℝ) * (d : ℝ)^2 = (d : ℝ)^3 by ring] at hh
  simpa only [C, mul_assoc, mul_left_comm, mul_comm, mul_one] using hh

/-- The actual centered double-hit contribution to D2 has any fixed inverse-square failure
allocation. The eventual threshold depends only on that allocation; `H`, `A`,
`Dv`, and every cap `K≤21log d` are quantified afterwards. -/
theorem eventually_initialCenteredDoubleReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialCenteredDoubleReceiver H v K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_doubleRemainder_metadata b hb] with d hmeta
  intro m γ hcal hγ0 hγ1 H Dv K A hH hDv hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialCenteredDoubleReceiver H v K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨_, _, hbad⟩
      apply hbad
      simp only [hHz, initialCenteredDoubleReceiver_zero, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  obtain ⟨hd, hs, hn⟩ := hmeta Dv K hDv hK
  exact initialCenteredDoubleReceiver_failure_le_of_metadata hd H K hH
    (lt_of_le_of_ne hA (Ne.symm hAz)) hb hγ0 hγ1 hcal hs hn

/-- The same concrete field fits the unchanged original graph-noise radius
and the geometric tail. The cap remains arbitrary up to `21log d`. -/
theorem eventually_initialCenteredDoubleReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialCenteredDoubleReceiver H v K)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialCenteredDoubleReceiver_failure_le b hb] with d hd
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

/-! ## `pair_fresh_tail_events` -/

section

/-! The literal final fresh vector in D3, under its complete receiver.
The scalar cutoff estimate below is additive: the verified cutoff module is
left unchanged. -/

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof Quantitative
  OriginalEstimatesProof.CorePhysical HorizontalSpaceSupport VerticalLongFiniteCoefficients
  VerticalCoarseEnvelope VerticalMPCollision

variable {d m : ℕ}

def initialFreshTransport : ℝ := 2000 * (8 * (2000 * (2000 * 2)))

theorem initialFreshTransport_pos : 0 < initialFreshTransport := by
  norm_num [initialFreshTransport]

/-- Coordinate energy transports through the exact `R I R R A` expression. -/
theorem qfBound_initialFreshCoordinateReceiver
    (v : Fin m → Fin d → ℝ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) (z : Fin m → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hz : z ⬝ᵥ z ≤ ρ^2) :
    QFBound (inverseInsertionReceiver v (offdiagReceiver v (offdiagLift v z)))
      (initialFreshTransport * ρ) := by
  have hf : frobInner (offdiagLift v z) (offdiagLift v z) ≤ (2 * ρ)^2 := by
    exact (offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG z).trans
      ((mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
  simpa only [initialFreshTransport, mul_assoc] using
    qfBound_inverseInsertionReceiver_offdiagReceiver v hγ0 hγ1 hG hH2 (X := offdiagLift v z)
      (offdiagProjection_idempotent _) (show 0 ≤ 2 * ρ by positivity) hf

theorem coordinate_energy_le_of_abs_le {z : Fin m → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hz : ∀ r, |z r| ≤ R) (hm : (m : ℝ) ≤ (d : ℝ)^2) :
    z ⬝ᵥ z ≤ ((d : ℝ) * R)^2 := by
  calc
    _ = ∑ r, (z r)^2 := by simp only [dotProduct, pow_two]
    _ ≤ ∑ _r : Fin m, R^2 := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hR).mpr (hz r)
    _ = (m : ℝ) * R^2 := by simp
    _ ≤ (d : ℝ)^2 * R^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg R)
    _ = _ := (mul_pow _ _ _).symm

/-- The fixed proper-word radius also decays as `d^(-5/2)` at the same cap. -/
theorem initialPairCutoff_geometric_tail {d : ℕ} (hd : 0 < d) :
    (7 / 8 : ℝ)^(initialPairCutoff d) ≤ (d : ℝ)^(-5 / 2 : ℝ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hb : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
    have he := Real.add_one_le_exp (-1 / 8 : ℝ)
    linarith
  calc
    _ ≤ (Real.exp (-1 / 8 : ℝ))^(initialPairCutoff d) :=
      pow_le_pow_left₀ (by norm_num) hb _
    _ = Real.exp ((-1 / 8 : ℝ) * (initialPairCutoff d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.exp_mul]
    _ ≤ Real.exp (Real.log (d : ℝ) * (-5 / 2)) := by
      apply Real.exp_le_exp.mpr
      have hk := initialPairCutoff_lower d
      linarith
    _ = _ := (Real.rpow_def_of_pos hdR _).symm

noncomputable def initialFreshTailReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  inverseInsertionReceiver v (offdiagReceiver v
    (offdiagLift v (initialFreshStemCoordinates H v K)))

/-- Common logarithmic metadata for both the final fresh vector and the
finite root-pair exclusions. It is uniform in the signed source and budget. -/
theorem eventually_initialFresh_metadata (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ Dv K : ℕ,
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      1 ≤ d ∧ 1 ≤ Real.log (d : ℝ) ∧ Dv + 2 * K + 3 ≤ d ∧
      (2 * (fixedWordCoreBase (128 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      initialFreshTransport * 8192 ≤ (d : ℝ) ∧ b * (K + 1 : ℝ) ≤ (d : ℝ) ∧
      initialFreshTransport * 8192 * (K : ℝ) * (2 * (Dv + 2 * K : ℝ) + 1) ≤
        (d : ℝ)^(1 / 16 : ℝ) := by
  let G : ℝ := 8 * (500 * (128 * 24 + 1))^300
  let C : ℝ := initialFreshTransport * 8192 * 21 * 87
  have hg := (((Real.isLittleO_pow_log_id_atTop (n := 300)).const_mul_left G).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hr := (((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 16)).const_mul_left C).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hn := (((Real.isLittleO_pow_log_id_atTop (n := 1)).const_mul_left (46 + 22 * b)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hc : ∀ᶠ d : ℕ in atTop, initialFreshTransport * 8192 ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hg, hr, hn, hl, hc, eventually_ge_atTop (1 : ℕ)] with
    d hg hr hn hl hc hd Dv K hDv hK
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hg' : G * Real.log (d : ℝ)^300 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by simpa only [Function.comp_def, id_eq,
      Real.norm_eq_abs, abs_of_nonneg hdR.le] using hg)
  have hn' : (46 + 22 * b) * Real.log (d : ℝ) ≤ (d : ℝ) :=
    (le_abs_self _).trans (by simpa only [Function.comp_def, id_eq, pow_one,
      Real.norm_eq_abs, abs_of_nonneg hdR.le] using hn)
  have hr' : C * Real.log (d : ℝ)^2 ≤ (d : ℝ)^(1 / 16 : ℝ) :=
    (le_abs_self _).trans (by simpa only [Function.comp_def, Real.rpow_two,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hdR.le _)] using hr)
  have hW : (Dv + K + 2 : ℝ) ≤ 24 * Real.log (d : ℝ) := by linarith
  have hR : (128 * (Dv + K + 2) + 1 : ℝ) ≤ (128 * 24 + 1) * Real.log (d : ℝ) := by
    linarith
  have hbase : 4 * (fixedWordCoreBase (128 * (Dv + K + 2)) : ℝ) ≤
      G * Real.log (d : ℝ)^300 := by
    unfold fixedWordCoreBase
    push_cast
    rw [← mul_assoc]
    norm_num1
    calc
      _ ≤ 8 * (500 * ((128 * 24 + 1) * Real.log (d : ℝ)))^300 := by gcongr
      _ = _ := by
        rw [show 500 * ((128 * 24 + 1) * Real.log (d : ℝ)) =
          (500 * (128 * 24 + 1)) * Real.log (d : ℝ) by ring, mul_pow]
        dsimp [G]
        ring
  have hdim : (Dv + 2 * K + 3 : ℝ) ≤ (d : ℝ) := by
    have := mul_nonneg hb.le (show 0 ≤ Real.log (d : ℝ) by linarith)
    nlinarith only [hDv, hK, hl, hn', this]
  have hk1 : (K + 1 : ℝ) ≤ 22 * Real.log (d : ℝ) := by linarith
  refine ⟨hd, hl, by exact_mod_cast hdim, ?_, hc, ?_, ?_⟩
  · apply (div_le_iff₀ hdR).mpr
    linarith only [hbase.trans hg']
  · have hh := mul_le_mul_of_nonneg_left hk1 hb.le
    nlinarith only [hh, hn', hl]
  · have hW' : 2 * (Dv + 2 * K : ℝ) + 1 ≤ 87 * Real.log (d : ℝ) := by linarith
    apply le_trans _ hr'
    calc
      _ ≤ initialFreshTransport * 8192 * (21 * Real.log (d : ℝ)) *
          (87 * Real.log (d : ℝ)) := by
        have := initialFreshTransport_pos.le
        gcongr
      _ = _ := by dsimp [C]; ring

theorem initialFresh_failure_share {d : ℕ} {K : ℕ} {b : ℝ}
    (hd : 1 ≤ d) (hb : 0 < b) (hbd : b * (K + 1 : ℝ) ≤ (d : ℝ)) :
    (K + 1 : ℝ) * (1 / (d : ℝ)^5) ≤ 1 / (b * (d : ℝ)^2) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (d : ℝ) ≤ (d : ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1 ≤ 3)
  apply (le_div_iff₀ (mul_pos hb (sq_pos_of_pos hdR))).mpr
  rw [show (K + 1 : ℝ) * (1 / (d : ℝ)^5) * (b * (d : ℝ)^2) =
    (b * (K + 1 : ℝ) * (d : ℝ)^2) / (d : ℝ)^5 by ring]
  apply (div_le_one (pow_pos hdR 5)).mpr
  have hh := mul_le_mul_of_nonneg_right (hbd.trans hp) (sq_nonneg (d : ℝ))
  convert hh using 1
  ring

/-- Actual final fresh endpoint at the fixed cap, with arbitrary inverse-square
failure allocation and the unchanged MP/H2 gates. -/
theorem eventually_initialFreshTailReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialFreshTailReceiver H v (initialPairCutoff d))
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_initialFresh_metadata b hb, hl] with d hmeta hl
  intro m γ hcal hγ0 hγ1 H Dv A hH hDv
  let K := initialPairCutoff d
  obtain ⟨hd, -, -, hs, hC, hbd, -⟩ := hmeta Dv K hDv (initialPairCutoff_upper hl)
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  let F : ℝ := A * 4^Dv
  let R : ℝ := 8192 * (F * (7 / 8 : ℝ)^K) * (d : ℝ)^(-7 / 16 : ℝ)
  have hR : 0 ≤ R := by dsimp [R, F]; positivity
  have hm : (m : ℝ) ≤ (d : ℝ)^2 := by
    apply (div_le_one (sq_pos_of_pos hdR)).mp
    rw [hcal]
    linarith only [hγ1]
  have hrad : initialFreshTransport * ((d : ℝ) * R) ≤ F * (d : ℝ)^(-3 / 8 : ℝ) := by
    have htail : (7 / 8 : ℝ)^K ≤ (d : ℝ)^(-5 / 2 : ℝ) := initialPairCutoff_geometric_tail hdpos
    calc
      _ = (initialFreshTransport * 8192) * F * (d : ℝ) *
          (7 / 8 : ℝ)^K * (d : ℝ)^(-7 / 16 : ℝ) := by dsimp [R]; ring
      _ ≤ (d : ℝ) * F * (d : ℝ) * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(-7 / 16 : ℝ) := by
        have := initialFreshTransport_pos.le
        have hF : 0 ≤ F := by dsimp [F]; positivity
        gcongr
      _ = F * (d : ℝ)^(-15 / 16 : ℝ) := by
        rw [show (d : ℝ) * F * (d : ℝ) * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(-7 / 16 : ℝ) =
          F * ((d : ℝ)^(2 : ℝ) * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(-7 / 16 : ℝ)) by
          rw [Real.rpow_two]; ring,
          ← Real.rpow_add hdR, ← Real.rpow_add hdR]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num))
        (by dsimp [F]; positivity)
  have hc := initialFreshStemCoordinates_max_failure_le_of_support hdpos H
    (horizontalSpace_support hH.1) (fun _ v => evaluateFramed_horizontalSpace_isSymm v H hH.1)
    hH.2.1 hA hH.2.2 hγ1 hcal K hs
  have hshare : 1 / (d : ℝ)^5 ≤ 1 / (b * (d : ℝ)^2) := by
    apply le_trans _ (initialFresh_failure_share hd hb hbd)
    exact le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg K))
  refine (measure_mono ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal hshare))
  rintro v ⟨hG, hH2, hbad⟩
  by_contra hn
  have hz : ∀ r, |initialFreshStemCoordinates H v K r| ≤ R := by
    intro r
    exact le_of_not_gt (fun hr => hn ⟨r, hr⟩)
  have he := coordinate_energy_le_of_abs_le hR hz hm
  have ht := qfBound_initialFreshCoordinateReceiver v hγ0 hγ1 hG hH2
    (initialFreshStemCoordinates H v K) (mul_nonneg hdR.le hR) he
  exact hbad (ht.mono hrad)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_boundary_events` -/

section

/-! The exact D2 discrepancy, including the finite occupied-row correction.
Weights are applied to the signed source before its moment is bounded. -/

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical HorizontalSpaceSupport HorizontalSourceMoments
  VerticalLongFiniteCoefficients

variable {d m : ℕ}

noncomputable def initialBoundaryWeight (d j : ℕ) (τ : FramedShape) : ℝ :=
  2 * ((FramedShape.stem j τ).squares : ℝ) / (d : ℝ)^2

theorem initialBoundaryWeight_transposeIso (d j : ℕ) (ν μ : FramedShape)
    (e : BipartiteShape.Iso ν.toShape.transpose μ.toShape) :
    initialBoundaryWeight d j ν = initialBoundaryWeight d j μ := by
  have hs := Fintype.card_congr e.square
  simp only [Fintype.card_fin] at hs
  change ν.squares = μ.squares at hs
  simp only [initialBoundaryWeight, FramedShape.stem_squares, hs]

theorem initialStemField_weighted (H : FramedCombination) (w : FramedShape → ℝ)
    (v : Fin m → Fin d → ℝ) (j : ℕ) :
    initialStemField (weightedSourceCombination w H) v j =
      ∑ τ ∈ H.support, H τ • (w τ • (FramedShape.stem j τ).toShape.matrix v) := by
  change (Finsupp.linearCombination ℝ (fun τ => (FramedShape.stem j τ).toShape.matrix v))
    (weightedSourceCombination w H) = _
  simp only [weightedSourceCombination, map_sum, Finsupp.linearCombination_single]
  apply Finset.sum_congr rfl
  intro τ _
  rw [smul_smul, mul_comm]

theorem initialBoundaryStemDiscrepancy_eq_weightedSource
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (j : ℕ)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hroom : ∀ τ ∈ H.support, (FramedShape.stem j τ).squares ≤ m) :
    initialBoundaryStemDiscrepancy H v γ j =
      initialStemField (weightedSourceCombination (initialBoundaryWeight d j) H) v j := by
  rw [initialBoundaryStemDiscrepancy_eq_squareWeighted H hH v γ j hcal hroom,
    initialStemField_weighted]
  rfl

noncomputable def initialBoundaryDiscrepancyReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (K : ℕ) : Mat d :=
  ∑ j ∈ Finset.range K, (-1 : ℝ)^j •
    inverseInsertionReceiver v (initialBoundaryStemDiscrepancy H v γ j)

/-- The calibration supplies the sample capacity used by the exact identity. -/
theorem initialBoundary_sample_capacity {d m : ℕ} (hd : 8 ≤ d) {γ : ℝ}
    (hγ : 1 / 4 ≤ γ) (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2) : d ≤ m := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hm := (div_eq_iff (ne_of_gt (sq_pos_of_pos hdR))).mp hcal
  have hh := mul_le_mul_of_nonneg_right hγ (sq_nonneg (d : ℝ))
  have hs := mul_le_mul_of_nonneg_left hd8 hdR.le
  have hdm : (d : ℝ) ≤ m := by nlinarith only [hm, hh, hs]
  exact_mod_cast hdm

/-- The entire actual boundary-discrepancy sum has any fixed inverse-square
failure allocation. The dimension threshold is uniform in every source. -/
theorem eventually_initialBoundaryDiscrepancyReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialBoundaryDiscrepancyReceiver H v γ K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialFresh_metadata b hb, eventually_ge_atTop (8 : ℕ)] with
    d hmeta hd8
  intro m γ hcal hγ0 hγ1 H Dv K A hH hDv hK
  obtain ⟨hd, -, hdim, hs, -, hbd, hcost⟩ := hmeta Dv K hDv hK
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  have hdm : d ≤ m := initialBoundary_sample_capacity hd8 hγ0 hcal
  let F : ℝ := A * 4^Dv
  let W : ℝ := 2 * (Dv + K : ℝ) / (d : ℝ)^2
  let R : ℝ := 4 * (W * F) * (d : ℝ)^(35 / 64 : ℝ)
  let L : ℝ := 2000 * (8 * 2000)
  let G := fun j => weightedSourceCombination (initialBoundaryWeight d j) H
  let E := fun j : Fin K => {v : Fin m → Fin d → ℝ |
    R^2 < frobInner (initialStemField (G j.val) v j.val) (initialStemField (G j.val) v j.val)}
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR : 0 ≤ R := by dsimp [R, F]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have heach (j : Fin K) : gaussianSample d m (E j) ≤ ENNReal.ofReal (1 / (d : ℝ)^5) := by
    have hsub := weightedSourceCombination_support (initialBoundaryWeight d j.val) H
    have hw : ∀ τ ∈ H.support, |initialBoundaryWeight d j.val τ| ≤ W := by
      intro τ hτ
      apply (initialBoundaryStemDiscrepancy_coefficient_abs_le (d := d) (j := j.val)
        (hH.2.1 τ hτ)).trans
      apply div_le_div_of_nonneg_right _ (sq_nonneg (d : ℝ))
      have hj : (j.val : ℝ) ≤ K := by exact_mod_cast j.isLt.le
      linarith
    have hproper : ∀ τ ∈ (G j.val).support, ProperHorizontalShape τ :=
      fun τ hτ => horizontalSpace_support hH.1 τ (hsub hτ)
    have hsymm (v : Fin m → Fin d → ℝ) : (evaluateFramed v (G j.val)).IsSymm := by
      rw [show G j.val = weightedSourceCombination (initialBoundaryWeight d j.val) H from rfl,
        evaluate_weightedSourceCombination]
      exact weightedHorizontalEvaluation_isSymm v _
        (initialBoundaryWeight_transposeIso d j.val) H hH.1
    have hL1 : finiteCoefficientL1 (G j.val) ≤ W * A :=
      (weightedSourceCombination_l1_le _ H hw).trans (mul_le_mul_of_nonneg_left hH.2.2 hW)
    have hs' : (2 * (fixedWordCoreBase (128 * (Dv + j.val + 2)) : ℝ)) / d ≤ 1 / 2 := by
      apply le_trans _ hs
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
      exact_mod_cast Nat.mul_le_mul_left 2
        (fixedWordCoreBase_mono (by omega : 128 * (Dv + j.val + 2) ≤ 128 * (Dv + K + 2)))
    have hh := initialStemField_frob_gate_failure_le hdpos (G j.val) hproper hsymm
      (fun τ hτ => hH.2.1 τ (hsub hτ)) (mul_nonneg hW hA) hL1
      (by linarith : 0 ≤ γ) hγ1 hcal j.val hs'
    have hr : (4 * (W * A * 4^Dv) * (7 / 8 : ℝ)^j.val)^2 * (d : ℝ)^(35 / 32 : ℝ) ≤ R^2 := by
      have hp : ((d : ℝ)^(35 / 64 : ℝ))^2 = (d : ℝ)^(35 / 32 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdR.le]
        norm_num
      dsimp [R, F]
      rw [show 4 * (W * (A * 4 ^ Dv)) * (d : ℝ)^(35 / 64 : ℝ) =
        (4 * (W * A * 4 ^ Dv)) * (d : ℝ)^(35 / 64 : ℝ) by ring]
      conv_rhs => rw [mul_pow, hp]
      have hpow : (7 / 8 : ℝ)^j.val ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hcoef : 0 ≤ 4 * (W * A * 4^Dv) := by positivity
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hcoef (by positivity))
          (mul_le_of_le_one_right hcoef hpow) 2)
        (Real.rpow_nonneg hdR.le _)
    exact (measure_mono (fun v hv => hr.trans_lt hv)).trans hh
  have hprob : gaussianSample d m (⋃ j, E j) ≤ ENNReal.ofReal ((K : ℝ) * (1 / (d : ℝ)^5)) := by
    apply (measure_iUnion_le _).trans
    rw [tsum_fintype]
    apply (Finset.sum_le_sum (fun j _ => heach j)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  have hshare : (K : ℝ) * (1 / (d : ℝ)^5) ≤ 1 / (b * (d : ℝ)^2) :=
    (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ K + 1) (by positivity)).trans
      (initialFresh_failure_share hd hb hbd)
  have hrad : (K : ℝ) * (L * R) ≤ F * (d : ℝ)^(-3 / 8 : ℝ) := by
    have hcoef : L * 8 * (K : ℝ) * (Dv + K : ℝ) ≤
        initialFreshTransport * 8192 * (K : ℝ) * (2 * (Dv + 2 * K : ℝ) + 1) := by
      have hW' : (Dv + K : ℝ) ≤ 2 * (Dv + 2 * K : ℝ) + 1 := by
        linarith [Nat.cast_nonneg Dv (α := ℝ), Nat.cast_nonneg K (α := ℝ)]
      have hC : L * 8 ≤ initialFreshTransport * 8192 := by norm_num [L, initialFreshTransport]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg K)) hW'
        (by positivity) (by have := initialFreshTransport_pos.le; positivity)
    calc
      _ = (L * 8 * (K : ℝ) * (Dv + K : ℝ)) * F *
          ((d : ℝ)^(-2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ)) := by
        dsimp [R, W]
        rw [Real.rpow_neg hdR.le, Real.rpow_two]
        ring
      _ ≤ (d : ℝ)^(1 / 16 : ℝ) * F * ((d : ℝ)^(-2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ)) := by
        have hh := hcoef.trans hcost
        have hF : 0 ≤ F := by dsimp [F]; positivity
        gcongr
      _ = F * (d : ℝ)^(-89 / 64 : ℝ) := by
        rw [show (d : ℝ)^(1 / 16 : ℝ) * F *
          ((d : ℝ)^(-2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ)) =
          F * ((d : ℝ)^(1 / 16 : ℝ) * (d : ℝ)^(-2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ)) by ring,
          ← Real.rpow_add hdR, ← Real.rpow_add hdR]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by dsimp [F]; positivity)
  refine (measure_mono ?_).trans (hprob.trans (ENNReal.ofReal_le_ofReal hshare))
  rintro v ⟨hMP, hH2, hbad⟩
  by_contra hn
  have hbound (j : ℕ) (hj : j < K) :
      QFBound ((-1 : ℝ)^j • inverseInsertionReceiver v
        (initialBoundaryStemDiscrepancy H v γ j)) (L * R) := by
    have he : frobInner (initialStemField (G j) v j) (initialStemField (G j) v j) ≤ R^2 := by
      exact le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, h⟩))
    have hroom : ∀ τ ∈ H.support, (FramedShape.stem j τ).squares ≤ m := by
      intro τ hτ
      have hh := hH.2.1 τ hτ
      change τ.squares + (τ.interior + 2) ≤ Dv at hh
      rw [FramedShape.stem_squares]
      omega
    have heq := initialBoundaryStemDiscrepancy_eq_weightedSource H hH.1 v γ j hcal hroom
    have ht := qfBound_inverseInsertionReceiver v hγ0 hγ1 hMP hH2
      (initialStemField_offDiag (G j) v j) hR he
    rw [heq]
    simpa only [abs_neg_one_pow, one_mul, L, mul_assoc] using ht.smul ((-1 : ℝ)^j)
  have ht := qfBound_sum_range hbound
  exact hbad (ht.mono hrad)

end EllipsoidFitting.Graph.BetaInsertion

end
