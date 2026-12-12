import proof.initial.pair_lambda_coordinates
import proof.initial.pair_double_remainder_moment
import graph.vertical.normal.occupied_eventual
import graph.vertical.tail_variance
import graph.vertical.finite.forcing_eventual
import proof.initial.pair_stem_gate
import proof.initial.pair_boundary_events
import proof.initial.pair_beta_d0_remainder_family
import proof.initial.pair_lambda_remainder_events

/-!
# Pair actual assembly

This module collects the following parts, each in its own section:

- `pair_normal_closure_moment`: D3's actual signed normal closure is controlled by the existing normal coordinate moments at every stem depth. No new graph-order hypothesis or closure-first pattern expansion is needed for this summa
- `pair_normal_closure_events`: The actual D3 normal closure under its full nested inverse receiver. The only new loss is a fixed constant and a polynomial in the logarithmic source/cap bounds. All original source parameters follow 
- `pair_stem_tail_events`
- `pair_actual_decomposition`: Exact finite-cap assembly of the actual X2 field. The family parameter is `T`; the D2/D3 cap is `K=T+1`. Thus created/beta sums run through `T`, while the inclusive normal/mixed alternating series run
- `pair_actual_assembly`: Finite QF and probability assembly for the actual ten X2 fields. This module provides only exact algebra, triangle inequalities, and union bounds. In particular it does not supply the mixed or rooted-
-/

/-! ## `pair_normal_closure_moment` -/

section

/-! D3's actual signed normal closure is controlled by the existing normal
coordinate moments at every stem depth. No new graph-order hypothesis or
closure-first pattern expansion is needed for this summand. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  OriginalEstimatesProof.CorePhysical VerticalLongNormalOccupied

variable {d m Dv : ℕ}

theorem normalComponent_eq_initialNormalStem (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) (j : Fin (K + 1)) :
    offdiagLift v (normalComponent H v K j) = initialNormalStemField H v j.val := by
  cases hj : j.val with
  | zero =>
    simp only [normalComponent, hj, ite_true, initialNormalStemField,
      FramedShape.stem, signedNormalWeight_eq_sum, map_sum, map_smul]
  | succ i =>
    simp only [normalComponent, hj, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel, normalStemSampleWeight, initialNormalStemField,
      VerticalLongNormalOccupied.root_stem_succ, map_sum, map_smul]

/-- Literal signed normal coordinates of the complete finite D3 closure. -/
noncomputable def initialNormalClosureCoordinates (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Fin m → ℝ :=
  ∑ j : Fin (K + 1), (-1 : ℝ)^j.val • normalComponent H v K j

theorem initialNormalClosureCoordinates_isPolyFn (H : FramedCombination)
    (K : ℕ) (a : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => initialNormalClosureCoordinates H v K a) := by
  simp only [initialNormalClosureCoordinates, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum Finset.univ (fun j _ => (normalComponent_isPolyFn H K j a).smul ((-1 : ℝ)^j.val))

theorem initialNormalClosureCoordinates_energy_integrable (H : FramedCombination) (K q : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ =>
      (initialNormalClosureCoordinates H v K ⬝ᵥ initialNormalClosureCoordinates H v K)^q)
      (gaussianSample d m) := by
  apply IsPolyFn.integrable
  exact (IsPolyFn.sum Finset.univ (fun a _ =>
    (initialNormalClosureCoordinates_isPolyFn H K a).mul
      (initialNormalClosureCoordinates_isPolyFn H K a))).pow q

theorem initialNormalClosureCoordinates_lift (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) :
    offdiagLift v (initialNormalClosureCoordinates H v K) =
      alternatingSeries (initialNormalStemField H v) K := by
  simp only [initialNormalClosureCoordinates, map_sum, map_smul,
    normalComponent_eq_initialNormalStem, alternatingSeries]
  exact Fin.sum_univ_eq_sum_range
    (fun k => (-1 : ℝ)^k • initialNormalStemField H v k) (K + 1)

private theorem sign_energy (j : ℕ) (x : Fin m → ℝ) :
    ((-1 : ℝ)^j • x) ⬝ᵥ ((-1 : ℝ)^j • x) = x ⬝ᵥ x := by
  have hs : ((-1 : ℝ)^j)^2 = 1 := by rw [← sq_abs, abs_neg_one_pow]; norm_num
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  calc
    _ = ((-1 : ℝ)^j)^2 * (x ⬝ᵥ x) := by ring
    _ = _ := by rw [hs, one_mul]

/-- All stem depths are summed before taking the moment. The source base is
`4^Dv`; only polynomial cap and size factors are introduced. -/
theorem integral_initialNormalClosureCoordinates_sixteen_le
    (hd : 0 < d) (H : FramedCombination) (K : ℕ) {A γ : ℝ}
    (hH : HorizontalBudget H Dv A) (hA : 0 ≤ A)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2) :
    (∫ v : Fin m → Fin d → ℝ,
      (initialNormalClosureCoordinates H v K ⬝ᵥ initialNormalClosureCoordinates H v K)^16
        ∂gaussianSample d m) ≤
      (((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3 * (A * 4^Dv))^32 /
        (d : ℝ)^15 := by
  let R : ℝ := 65536 * (Dv + K + 2 : ℝ)^3 * (A * 4^Dv) / d
  have hi (j : Fin (K + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (K + 1)))) :
      Integrable (fun v : Fin m → Fin d → ℝ =>
        (((-1 : ℝ)^j.val • normalComponent H v K j) ⬝ᵥ
          ((-1 : ℝ)^j.val • normalComponent H v K j))^16) (gaussianSample d m) := by
    simp_rw [sign_energy]
    exact normalComponent_energy_pow_integrable H K j 16
  have hm (j : Fin (K + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (K + 1)))) :
      (∫ v : Fin m → Fin d → ℝ,
        (((-1 : ℝ)^j.val • normalComponent H v K j) ⬝ᵥ
          ((-1 : ℝ)^j.val • normalComponent H v K j))^16 ∂gaussianSample d m) ≤
        (d : ℝ)^17 * R^32 := by
    simp_rw [sign_energy]
    exact integral_normalComponent_energy_sixteen_le hd H hH.1 hH.2.1
      hA hH.2.2 hγ hγ1 hcal hsmall j
  have hh := integral_vector_sum_energy_sixteen_le (gaussianSample d m)
    (Finset.univ : Finset (Fin (K + 1)))
    (fun j v => (-1 : ℝ)^j.val • normalComponent H v K j) ((d : ℝ)^17) R hi hm
  change (∫ v : Fin m → Fin d → ℝ,
    (initialNormalClosureCoordinates H v K ⬝ᵥ initialNormalClosureCoordinates H v K)^16
      ∂gaussianSample d m) ≤ _ at hh
  apply hh.trans_eq
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, R]
  rw [← mul_div_assoc, div_pow]
  field_simp [hdR]

/-- A coordinate-energy bound for this concrete closure immediately controls
the full nested receiver in rho7 under the original MP and H2 gates. -/
theorem qfBound_initialNormalClosure_receiver
    (H : FramedCombination) (v : Fin m → Fin d → ℝ) (K : ℕ) {γ : ℝ}
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hG : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
      (2 * Real.sqrt γ * (1001 / 1000 : ℝ)))
    (hH2 : ‖H2Covariance.h2Gram v‖ ≤ 2) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : initialNormalClosureCoordinates H v K ⬝ᵥ
      initialNormalClosureCoordinates H v K ≤ ρ^2) :
    QFBound (inverseInsertionReceiver v
      (offdiagReceiver v (alternatingSeries (initialNormalStemField H v) K)))
      (2000 * (8 * (2000 * (2000 * (2 * ρ))))) := by
  rw [← initialNormalClosureCoordinates_lift]
  have hf : frobInner (offdiagLift v (initialNormalClosureCoordinates H v K))
      (offdiagLift v (initialNormalClosureCoordinates H v K)) ≤ (2 * ρ)^2 := by
    apply (offdiagLift_frob_le_of_mp_window v hγ0 hγ1 hG _).trans
    nlinarith only [hc]
  exact qfBound_inverseInsertionReceiver_offdiagReceiver v hγ0 hγ1 hG hH2
    (offdiagProjection_idempotent _) (by positivity) hf

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_normal_closure_events` -/

section

/-! The actual D3 normal closure under its full nested inverse receiver.
The only new loss is a fixed constant and a polynomial in the logarithmic
source/cap bounds. All original source parameters follow the dimension cutoff. -/

open Matrix MeasureTheory Filter Asymptotics
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof Quantitative
  OriginalEstimatesProof.CorePhysical VerticalLongNormalOccupied VerticalCoarseEnvelope
  VerticalLongFiniteCoefficients

variable {d m Dv : ℕ}

noncomputable def initialNormalClosureReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  inverseInsertionReceiver v
    (offdiagReceiver v (alternatingSeries (initialNormalStemField H v) K))

@[simp] theorem initialNormalClosureReceiver_zero (v : Fin m → Fin d → ℝ) (K : ℕ) :
    initialNormalClosureReceiver 0 v K = 0 := by
  simp only [initialNormalClosureReceiver, initialNormalStemField, Finsupp.support_zero,
    Finset.sum_empty, alternatingSeries, smul_zero, Finset.sum_const_zero,
    offdiagReceiver, map_zero, Matrix.mulVec_zero, inverseInsertionReceiver_zero]

private def normalClosureTransport : ℝ := 2000 * (8 * (2000 * (2000 * 2)))

private theorem normalClosureTransport_pos : 0 < normalClosureTransport := by
  unfold normalClosureTransport
  positivity

/-- The fixed word condition and the complete Markov numerator follow from
`Dv≤ log d`, `K≤21log d`, uniformly in the source and its coefficient budget. -/
private theorem eventually_normalClosure_metadata (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ Dv K : ℕ,
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      0 < d ∧
      (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2 ∧
      b * (normalClosureTransport * (((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3))^32 ≤
        (d : ℝ) := by
  let G : ℝ := 8 * (500 * (32 * 24 + 1))^300
  let C : ℝ := normalClosureTransport * 22 * 65536 * 24^3
  have hg := (((Real.isLittleO_pow_log_id_atTop (n := 300)).const_mul_left G).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hn := (((Real.isLittleO_pow_log_id_atTop (n := 128)).const_mul_left (b * C^32)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hg, hn, hl, eventually_ge_atTop (1 : ℕ)] with d hg hn hl hd Dv K hDv hK
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hg' : G * Real.log (d : ℝ)^300 ≤ (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg hdR.le] using hg)
  have hn' : (b * C^32) * Real.log (d : ℝ)^128 ≤ (d : ℝ) :=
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
  have hcost : normalClosureTransport * (((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3) ≤
      C * Real.log (d : ℝ)^4 := by
    calc
      _ ≤ normalClosureTransport * ((22 * Real.log (d : ℝ)) * 65536 *
          (24 * Real.log (d : ℝ))^3) := by
        have := normalClosureTransport_pos.le
        gcongr
      _ = _ := by dsimp [C]; ring
  refine ⟨by omega, hsmall, ?_⟩
  have hcost0 : 0 ≤ normalClosureTransport *
      (((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3) := by
    have := normalClosureTransport_pos.le
    positivity
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcost0 hcost 32) hb.le
  apply hp.trans
  convert hn' using 1
  rw [mul_pow, ← pow_mul]
  ring

/-- Markov at the original `A*4^Dv` source scale, after the full actual
normal-closure receiver. The inverse and coordinates need not be independent. -/
private theorem initialNormalClosureReceiver_failure_le_of_metadata
    (hd : 0 < d) (H : FramedCombination) (K : ℕ) {A γ b : ℝ}
    (hH : HorizontalBudget H Dv A) (hA : 0 < A) (hb : 0 < b)
    (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    (hcal : (m : ℝ) / (d : ℝ)^2 = γ / 2)
    (hsmall : (2 * (fixedWordCoreBase (32 * (Dv + K + 2)) : ℝ)) / d ≤ 1 / 2)
    (hnumeric : b * (normalClosureTransport *
      (((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3))^32 ≤ (d : ℝ)) :
    gaussianSample d m {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
        (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
      ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
      ¬QFBound (initialNormalClosureReceiver H v K)
        ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
      ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let F : ℝ := A * 4^Dv
  let C : ℝ := ((K : ℝ) + 1) * 65536 * (Dv + K + 2 : ℝ)^3
  let R : ℝ := F * (d : ℝ)^(-3 / 8 : ℝ) / normalClosureTransport
  have hF : 0 < F := by dsimp [F]; positivity
  have hL := normalClosureTransport_pos
  have hR : 0 < R := by dsimp [R]; positivity
  have hi := (initialNormalClosureCoordinates_energy_integrable (d := d) (m := m) H K 16).div_const (R^32)
  have hm : (∫ v : Fin m → Fin d → ℝ,
      (initialNormalClosureCoordinates H v K ⬝ᵥ initialNormalClosureCoordinates H v K)^16
        ∂gaussianSample d m) ≤ (C * F)^32 / (d : ℝ)^15 := by
    simpa only [C, F, mul_assoc] using integral_initialNormalClosureCoordinates_sixteen_le
      hd H K hH hA.le (by linarith only [hγ0] : 0 ≤ γ) hγ1 hcal hsmall
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialNormalClosureReceiver H v K) (F * (d : ℝ)^(-3 / 8 : ℝ))) :
      1 ≤ (initialNormalClosureCoordinates H v K ⬝ᵥ
        initialNormalClosureCoordinates H v K)^16 / R^32 := by
    have hlarge : R^2 < initialNormalClosureCoordinates H v K ⬝ᵥ
        initialNormalClosureCoordinates H v K := by
      by_contra hn
      have he := qfBound_initialNormalClosure_receiver H v K hγ0 hγ1 hv.1 hv.2.1 hR.le
        (le_of_not_gt hn)
      apply hv.2.2
      have hrad : normalClosureTransport * R = F * (d : ℝ)^(-3 / 8 : ℝ) := by
        dsimp only [R]
        field_simp [hL.ne']
      rw [← hrad]
      simpa only [initialNormalClosureReceiver, normalClosureTransport, mul_assoc] using he
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    simpa only [one_mul, ← pow_mul] using
      pow_le_pow_left₀ (sq_nonneg R) hlarge.le 16
  have hmeasure := hi.measure_le_integral (s := {v |
      QFBound (offdiagGram v - (1 + γ) • (1 : Mat m)) (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialNormalClosureReceiver H v K) (F * (d : ℝ)^(-3 / 8 : ℝ))})
    (Filter.Eventually.of_forall (fun v => div_nonneg
      (pow_nonneg (vector_energy_nonneg _) 16) (pow_nonneg hR.le 32))) hsub
  apply hmeasure.trans
  apply ENNReal.ofReal_le_ofReal
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hm (pow_nonneg hR.le 32)).trans
  have he : ((C * F)^32 / (d : ℝ)^15) / R^32 =
      (normalClosureTransport * C)^32 / (d : ℝ)^3 := by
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

/-- The actual normal contribution to D3 has any fixed inverse-square failure
allocation. The eventual threshold depends only on that allocation; `H`, `A`,
`Dv`, and every cap `K≤21log d` are quantified afterwards. -/
theorem eventually_initialNormalClosureReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialNormalClosureReceiver H v K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_normalClosure_metadata b hb] with d hmeta
  intro m γ hcal hγ0 hγ1 H Dv K A hH hDv hK
  have hA : 0 ≤ A := (finiteCoefficientL1_nonneg H).trans hH.2.2
  by_cases hAz : A = 0
  · have hHz : H = 0 := eq_zero_of_finiteCoefficientL1_le_zero H
      (by simpa only [hAz] using hH.2.2)
    have he : {v : Fin m → Fin d → ℝ |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialNormalClosureReceiver H v K)
          ((A * 4^Dv) * (d : ℝ)^(-3 / 8 : ℝ))} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨_, _, hbad⟩
      apply hbad
      simp only [hHz, initialNormalClosureReceiver_zero, hAz, zero_mul]
      exact QFBound.zero le_rfl
    rw [he, measure_empty]
    exact bot_le
  obtain ⟨hd, hs, hn⟩ := hmeta Dv K hDv hK
  exact initialNormalClosureReceiver_failure_le_of_metadata hd H K hH
    (lt_of_le_of_ne hA (Ne.symm hAz)) hb hγ0 hγ1 hcal hs hn

/-- The same concrete field fits the unchanged original graph-noise radius
and the geometric tail. The cap remains arbitrary up to `21log d`. -/
theorem eventually_initialNormalClosureReceiver_original_radius_failure_le
    (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (N Dv q K : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      1 ≤ q → (rawVertexBudget N Dv : ℝ) ≤ Real.log d → (K : ℝ) ≤ 21 * Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialNormalClosureReceiver H v K)
          (rawGraphNoise d q N Dv A + tailEnvelope (1 / 16 : ℝ) N)} ≤
        ENNReal.ofReal (1 / (b * (d : ℝ)^2)) := by
  filter_upwards [eventually_initialNormalClosureReceiver_failure_le b hb] with d hd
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

/-! ## `pair_stem_tail_events` -/

section

open Matrix MeasureTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  HorizontalSpaceSupport VerticalLongFiniteCoefficients VerticalMPCollision

variable {d m : ℕ}

/-- The actual signed endpoint in D2, including its aspect-ratio coefficient. -/
noncomputable def initialStemTailReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (K : ℕ) : Mat d :=
  (γ * (-1 : ℝ)^K) • inverseInsertionReceiver v (initialStemField H v K)

theorem eventually_initialStemTailReceiver_failure_le (b : ℝ) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      (m : ℝ) / (d : ℝ)^2 = γ / 2 → 1 / 4 ≤ γ → γ ≤ 3 / 4 →
      ∀ (H : FramedCombination) (Dv : ℕ) (A : ℝ), HorizontalBudget H Dv A →
      (Dv : ℝ) ≤ Real.log d →
      gaussianSample d m {v |
        QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
          (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧
        ‖H2Covariance.h2Gram v‖ ≤ 2 ∧
        ¬QFBound (initialStemTailReceiver H v γ (initialPairCutoff d))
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
  let R : ℝ := (4 * F * (7 / 8 : ℝ)^K) * (d : ℝ)^(35 / 64 : ℝ)
  have hR : 0 ≤ R := by dsimp [R, F]; positivity
  have hR2 : R^2 = (4 * F * (7 / 8 : ℝ)^K)^2 * (d : ℝ)^(35 / 32 : ℝ) := by
    dsimp [R]
    rw [mul_pow]
    congr 1
    simpa only [Real.rpow_two] using
      (Real.rpow_mul hdR.le (35 / 64 : ℝ) 2).symm.trans (by norm_num)
  have hrad : 2000 * (8 * (2000 * R)) ≤ F * (d : ℝ)^(-3 / 8 : ℝ) := by
    have htail : (7 / 8 : ℝ)^K ≤ (d : ℝ)^(-5 / 2 : ℝ) := initialPairCutoff_geometric_tail hdpos
    have hC' : (2000 : ℝ) * (8 * 2000) * 4 ≤ (d : ℝ) := by
      apply le_trans _ hC
      norm_num [initialFreshTransport]
    calc
      _ = (2000 * (8 * 2000) * 4 : ℝ) * F * (7 / 8 : ℝ)^K * (d : ℝ)^(35 / 64 : ℝ) := by
        dsimp [R]; ring
      _ ≤ (d : ℝ) * F * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ) := by
        have hF : 0 ≤ F := by dsimp [F]; positivity
        gcongr
      _ = F * (d : ℝ)^(-61 / 64 : ℝ) := by
        rw [show (d : ℝ) * F * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ) =
          F * ((d : ℝ)^(1 : ℝ) * (d : ℝ)^(-5 / 2 : ℝ) * (d : ℝ)^(35 / 64 : ℝ)) by
          rw [Real.rpow_one]; ring,
          ← Real.rpow_add hdR, ← Real.rpow_add hdR]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) (by dsimp [F]; positivity)
  have hc := initialStemField_frob_gate_failure_le hdpos H (horizontalSpace_support hH.1)
    (fun v => evaluateFramed_horizontalSpace_isSymm v H hH.1) hH.2.1 hA hH.2.2
    (by linarith : 0 ≤ γ) hγ1 hcal K hs
  have hshare : 1 / (d : ℝ)^5 ≤ 1 / (b * (d : ℝ)^2) := by
    apply le_trans _ (initialFresh_failure_share hd hb hbd)
    exact le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg K))
  refine (measure_mono ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal hshare))
  rintro v ⟨hG, hH2, hbad⟩
  by_contra hn
  have he : frobInner (initialStemField H v K) (initialStemField H v K) ≤ R^2 := by
    rw [hR2]
    exact le_of_not_gt hn
  have ht := qfBound_inverseInsertionReceiver v hγ0 hγ1 hG hH2
    (initialStemField_offDiag H v K) hR he
  have hsign : |γ * (-1 : ℝ)^K| ≤ 1 := by
    rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by linarith : 0 ≤ γ)]
    linarith
  have hscaled := qfBound_smul_of_abs_le ht (by positivity) hsign
  simp only [one_mul] at hscaled
  exact hbad (hscaled.mono hrad)

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_actual_decomposition` -/

section

/-! Exact finite-cap assembly of the actual X2 field. The family parameter is
`T`; the D2/D3 cap is `K=T+1`. Thus created/beta sums run through `T`, while
the inclusive normal/mixed alternating series run through `T+1`.
No quantitative mixed or rooted-beta estimate is asserted here. -/

open Matrix
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
  PatternExpansion RemainingScaffold.VerticalLong.SingleHitDefect

variable {d m : ℕ}

noncomputable def initialMixedClosureReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (K : ℕ) : Mat d :=
  inverseInsertionReceiver v (offdiagReceiver v
    (alternatingSeries (initialMixedStemField H v) K))

noncomputable def initialBetaLeadingReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  offdiagReceiver v (initialBetaFamilySequence H T d v 0)

noncomputable def initialBetaRemainderReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  offdiagReceiver v (initialBetaSource H v (T + 1) - initialBetaFamilySequence H T d v 0)

noncomputable def initialCreatedInsertionReceiver (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (T : ℕ) : Mat d :=
  inverseInsertionReceiver v
    (familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0)

private theorem receiver_add (v : Fin m → Fin d → ℝ) (X Y : Mat d) :
    offdiagReceiver v (X + Y) = offdiagReceiver v X + offdiagReceiver v Y := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  simpa only [hR] using R.map_add X Y

private theorem receiver_sub (v : Fin m → Fin d → ℝ) (X Y : Mat d) :
    offdiagReceiver v (X - Y) = offdiagReceiver v X - offdiagReceiver v Y := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  simpa only [hR] using R.map_sub X Y

private theorem receiver_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (X : Mat d) :
    offdiagReceiver v (c • X) = c • offdiagReceiver v X := by
  obtain ⟨R, hR⟩ := exists_linearMap_eq_offdiagReceiver v
  simpa only [hR] using R.map_smul c X

private theorem insertionReceiver_neg (v : Fin m → Fin d → ℝ) (X : Mat d) :
    inverseInsertionReceiver v (-X) = -inverseInsertionReceiver v X :=
  (inverseInsertionReceiverLinearMap v).map_neg X

/-- The receiver remainder is exactly the two concrete rho3 fields. This
identity is optional for assembly, which retains their literal difference. -/
theorem initialBetaRemainderReceiver_eq_actual_rests
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (T : ℕ) (hd : d ≠ 0) :
    initialBetaRemainderReceiver H v T = offdiagReceiver v
      (initialBetaATRestField H v (T + 1) +
        diagonalLift v (matrixDiagonalLinearMap d (initialBetaD0RestField H v (T + 1)))) := by
  unfold initialBetaRemainderReceiver
  rw [initialBetaSource_eq_lead_add_rests H (HorizontalSpaceSupport.horizontalSpace_support hH)
    (T + 1) hd v, ← initialBetaLeadField_eq_family H T v]
  congr 1
  abel

/-- D3 after distributing the exact nested receiver. The final fresh vector
and finite exclusions are retained at every finite cap, including zero. -/
theorem inverseInsertionReceiver_initial_stem_closure_components
    (H : FramedCombination) (v : Fin m → Fin d → ℝ)
    (hG : IsUnit (offdiagGram v).det) (K : ℕ) :
    inverseInsertionReceiver v (alternatingSeries (initialStemField H v) K) =
      initialMixedClosureReceiver H v K + initialNormalClosureReceiver H v K +
        initialPairExclusionReceiver H v K + (-1 : ℝ)^K • initialFreshTailReceiver H v K := by
  have hh := inverseInsertionReceiver_initial_stem_closure H v hG K
  change inverseInsertionReceiver v (alternatingSeries (initialStemField H v) K) =
    inverseInsertionReceiver v (offdiagReceiver v
      (alternatingSeries (initialMixedStemField H v) K +
        alternatingSeries (initialNormalStemField H v) K +
        (∑ j ∈ Finset.range K, (-1 : ℝ)^j • initialRootPairExclusionField H v j) +
        (-1 : ℝ)^K • offdiagLift v (initialFreshStemCoordinates H v K))) at hh
  simpa only [receiver_add, receiver_smul, inverseInsertionReceiver_add,
    inverseInsertionReceiver_smul, initialMixedClosureReceiver, initialNormalClosureReceiver,
    initialPairExclusionReceiver, initialFreshTailReceiver] using hh

/-- The actual X2 decomposition at `K=T+1`. The created term is positive,
the centered double-hit term is negative, and no final endpoint is discarded. -/
theorem inverseInsertionReceiver_actual_decomposition
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (T : ℕ) :
    inverseInsertionReceiver v (evaluateFramed v H) =
      (1 - γ) • initialMixedClosureReceiver H v (T + 1) +
        initialBetaLeadingReceiver H v T + initialBetaRemainderReceiver H v T +
        initialCreatedInsertionReceiver H v T - initialCenteredDoubleReceiver H v T +
        (1 - γ) • (initialNormalClosureReceiver H v (T + 1) +
          initialPairExclusionReceiver H v (T + 1) +
          (-1 : ℝ)^(T + 1) • initialFreshTailReceiver H v (T + 1)) +
        initialStemTailReceiver H v γ (T + 1) +
        initialBoundaryDiscrepancyReceiver H v γ (T + 1) := by
  have hd2 := inverseInsertionReceiver_initial_stem_decomposition H v hG γ (T + 1)
  have hcollision := initialFreshStemCollision_signed_eq_created H hH v T
  change (∑ j ∈ Finset.range (T + 1), (-1 : ℝ)^j • initialFreshStemCollision H v j) =
    -familyWrap v (signedCreatedFrame H T) (signedCreatedCoefficient H T d m) 0 +
      initialCenteredDoubleRemainder H v T at hcollision
  have hbeta : offdiagReceiver v (initialBetaSource H v (T + 1)) =
      initialBetaLeadingReceiver H v T + initialBetaRemainderReceiver H v T := by
    simp only [initialBetaLeadingReceiver, initialBetaRemainderReceiver, receiver_sub]
    abel
  rw [inverseInsertionReceiver_initial_stem_closure_components H v hG,
    hbeta, hcollision, inverseInsertionReceiver_add, insertionReceiver_neg] at hd2
  change inverseInsertionReceiver v (evaluateFramed v H) =
    (1 - γ) • (initialMixedClosureReceiver H v (T + 1) +
      initialNormalClosureReceiver H v (T + 1) + initialPairExclusionReceiver H v (T + 1) +
      (-1 : ℝ)^(T + 1) • initialFreshTailReceiver H v (T + 1)) +
    (initialBetaLeadingReceiver H v T + initialBetaRemainderReceiver H v T) -
    (-initialCreatedInsertionReceiver H v T + initialCenteredDoubleReceiver H v T) +
    initialStemTailReceiver H v γ (T + 1) +
    initialBoundaryDiscrepancyReceiver H v γ (T + 1) at hd2
  rw [hd2]
  module

/-- Named parts of the actual finite-cap identity, for allocating radii and
failure probabilities without hiding which estimates remain to be proved. -/
inductive InitialX2Part
  | mixed | betaLeading | betaRemainder | created | centeredDouble
  | normal | exclusion | freshTail | stemTail | boundary
  deriving DecidableEq

namespace InitialX2Part

def all : Finset InitialX2Part :=
  {mixed, betaLeading, betaRemainder, created, centeredDouble,
    normal, exclusion, freshTail, stemTail, boundary}

instance : Fintype InitialX2Part :=
  ⟨all, by intro i; cases i <;> simp [all]⟩

theorem all_eq_univ : all = Finset.univ := rfl

theorem card_eq_ten : Fintype.card InitialX2Part = 10 := by
  rw [← Finset.card_univ, ← all_eq_univ]
  simp [all]

end InitialX2Part

/-- These are the unscaled fields appearing in the existing endpoint theorems.
The mixed and rooted beta-leading entries remain explicit quantitative inputs. -/
noncomputable def initialX2Component (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : InitialX2Part → Mat d
  | .mixed => initialMixedClosureReceiver H v (T + 1)
  | .betaLeading => initialBetaLeadingReceiver H v T
  | .betaRemainder => initialBetaRemainderReceiver H v T
  | .created => initialCreatedInsertionReceiver H v T
  | .centeredDouble => initialCenteredDoubleReceiver H v T
  | .normal => initialNormalClosureReceiver H v (T + 1)
  | .exclusion => initialPairExclusionReceiver H v (T + 1)
  | .freshTail => initialFreshTailReceiver H v (T + 1)
  | .stemTail => initialStemTailReceiver H v γ (T + 1)
  | .boundary => initialBoundaryDiscrepancyReceiver H v γ (T + 1)

noncomputable def initialX2Coefficient (γ : ℝ) (T : ℕ) : InitialX2Part → ℝ
  | .mixed | .normal | .exclusion => 1 - γ
  | .centeredDouble => -1
  | .freshTail => (1 - γ) * (-1 : ℝ)^(T + 1)
  | _ => 1

theorem initialX2Coefficient_abs_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T : ℕ) (i : InitialX2Part) : |initialX2Coefficient γ T i| ≤ 1 := by
  have h : |1 - γ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  cases i <;> simp only [initialX2Coefficient, abs_one, abs_neg, abs_mul,
    abs_neg_one_pow, mul_one] <;> first | exact h | exact le_rfl

theorem inverseInsertionReceiver_eq_sum_actual_components
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det) (γ : ℝ) (T : ℕ) :
    inverseInsertionReceiver v (evaluateFramed v H) =
      ∑ i, initialX2Coefficient γ T i • initialX2Component H v γ T i := by
  rw [inverseInsertionReceiver_actual_decomposition H hH v hG γ T,
    ← InitialX2Part.all_eq_univ]
  simp only [InitialX2Part.all, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, not_false_eq_true,
    initialX2Coefficient, initialX2Component, one_smul, neg_one_smul]
  module

end EllipsoidFitting.Graph.BetaInsertion

end

/-! ## `pair_actual_assembly` -/

section

/-! Finite QF and probability assembly for the actual ten X2 fields.
This module provides only exact algebra, triangle inequalities, and union
bounds. In particular it does not supply the mixed or rooted-beta estimates. -/

open Matrix MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.BetaInsertion

open CompressedLiftGram JacobiKernel ProperRecursion OriginalEstimatesProof
open RemainingScaffold.InitialInsertion

variable {d m : ℕ}

/-- Ten bounds on the actual fields imply a bound on the actual inverse
insertion. The coefficients and alternating endpoint signs cost at most one. -/
theorem qfBound_initialTrueInverseInsertion_of_components
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hfield : ∀ i, QFBound (initialX2Component H v γ T i) (r i)) :
    QFBound (initialTrueInverseInsertion H v) (∑ i, r i) := by
  rw [initialTrueInverseInsertion_eq_inverseInsertionReceiver H v hG,
    inverseInsertionReceiver_eq_sum_actual_components H hH v hG γ T]
  apply QFBound.sum Finset.univ
  intro i _
  simpa only [one_mul] using qfBound_smul_of_abs_le (hfield i) (hr i)
    (initialX2Coefficient_abs_le_one hγ0 hγ1 T i)

/-- A common component radius is useful after each endpoint has been
converted to the same original graph-noise/tail envelope. -/
theorem qfBound_initialTrueInverseInsertion_of_common_radius
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (v : Fin m → Fin d → ℝ) (hG : IsUnit (offdiagGram v).det)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (T : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (hfield : ∀ i, QFBound (initialX2Component H v γ T i) r) :
    QFBound (initialTrueInverseInsertion H v) (10 * r) := by
  have h := qfBound_initialTrueInverseInsertion_of_components H hH v hG hγ0 hγ1 T
    (fun _ => r) (fun _ => hr) hfield
  simpa only [Finset.sum_const, Finset.card_univ, InitialX2Part.card_eq_ten, nsmul_eq_mul,
    Nat.cast_ofNat] using h

/-- The original MP window and the H2 gate used by the concrete endpoint
theorems. The MP part itself supplies the inverse needed for the exact identity. -/
def initialX2SampleGate (v : Fin m → Fin d → ℝ) (γ : ℝ) : Prop :=
  QFBound (offdiagGram v - (1 + γ) • (1 : Mat m))
    (2 * Real.sqrt γ * (1001 / 1000 : ℝ)) ∧ ‖H2Covariance.h2Gram v‖ ≤ 2

/-- A failed actual X2 bound lies in one of the ten concrete component bad
events. No independence or measurability premise is added to the source. -/
theorem initialTrueInverseInsertion_failure_le_sum_components
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    {γ : ℝ} (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i) :
    gaussianSample d m {v | initialX2SampleGate v γ ∧
      ¬QFBound (initialTrueInverseInsertion H v) (∑ i, r i)} ≤
      ∑ i, gaussianSample d m {v | initialX2SampleGate v γ ∧
        ¬QFBound (initialX2Component H v γ T i) (r i)} := by
  let B := fun i : InitialX2Part => {v : Fin m → Fin d → ℝ |
    initialX2SampleGate v γ ∧ ¬QFBound (initialX2Component H v γ T i) (r i)}
  have hsub : {v : Fin m → Fin d → ℝ | initialX2SampleGate v γ ∧
      ¬QFBound (initialTrueInverseInsertion H v) (∑ i, r i)} ⊆ ⋃ i, B i := by
    rintro v ⟨hgate, hbad⟩
    by_contra hn
    have hfield : ∀ i, QFBound (initialX2Component H v γ T i) (r i) := by
      intro i
      by_contra hi
      exact hn (Set.mem_iUnion.mpr ⟨i, hgate, hi⟩)
    have hG := MPInverse.isUnit_det_of_mp_window hγ0 hγ1 hgate.1
    exact hbad (qfBound_initialTrueInverseInsertion_of_components H hH v hG
      (by linarith) (by linarith) T r hr hfield)
  apply (measure_mono hsub).trans
  simpa only [tsum_fintype, B] using measure_iUnion_le B

/-- Endpoint failure budgets add over the ten actual fields. This is an
assembly theorem, not an assertion that the missing endpoint bounds hold. -/
theorem initialTrueInverseInsertion_failure_le_of_component_bounds
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    {γ : ℝ} (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i)
    (p : InitialX2Part → ℝ≥0∞)
    (hprob : ∀ i, gaussianSample d m {v | initialX2SampleGate v γ ∧
      ¬QFBound (initialX2Component H v γ T i) (r i)} ≤ p i) :
    gaussianSample d m {v | initialX2SampleGate v γ ∧
      ¬QFBound (initialTrueInverseInsertion H v) (∑ i, r i)} ≤ ∑ i, p i :=
  (initialTrueInverseInsertion_failure_le_sum_components H hH hγ0 hγ1 T r hr).trans
    (Finset.sum_le_sum (fun i _ => hprob i))

/-- Adding the original horizontal-source gate only restricts the bad event.
The caller retains complete control of all component radii and probabilities. -/
theorem initialTrueInverseInsertion_source_gated_failure_le_of_component_bounds
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    {γ RH : ℝ} (hγ0 : 1 / 4 ≤ γ) (hγ1 : γ ≤ 3 / 4) (T : ℕ)
    (r : InitialX2Part → ℝ) (hr : ∀ i, 0 ≤ r i)
    (p : InitialX2Part → ℝ≥0∞)
    (hprob : ∀ i, gaussianSample d m {v | initialX2SampleGate v γ ∧
      ¬QFBound (initialX2Component H v γ T i) (r i)} ≤ p i) :
    gaussianSample d m {v | QFBound (evaluateFramed v H) RH ∧
      initialX2SampleGate v γ ∧ ¬QFBound (initialTrueInverseInsertion H v) (∑ i, r i)} ≤
      ∑ i, p i := by
  refine (measure_mono ?_).trans
    (initialTrueInverseInsertion_failure_le_of_component_bounds H hH hγ0 hγ1 T r hr p hprob)
  intro v hv
  exact hv.2

end EllipsoidFitting.Graph.BetaInsertion

end
