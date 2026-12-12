import graph.vertical.physical.feature_moments
import graph.vertical.receiver_leave_one_row
import graph.vertical.fresh.split_coefficient_measurable
import proof.jacobi_kernel_events
import graph.vertical.tail_variance
import proof.family_events

/-!
# Geometric mass envelope

This module collects the following parts, each in its own section:

- `conditional_inverse_receiver`
- `geometric_mass_envelope`
-/

/-! ## `conditional_inverse_receiver` -/

section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.PhysicalReceiverMoments
open CompressedLiftGram RadialRowDecoupling RemainingScaffold.RadialCoefficientTransfer
open MPInsertion.GaussianIBP

theorem measurableSet_rowMPGate {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (r : Fin m) (γ : ℝ) :
    MeasurableSet {x : Fin d → ℝ |
      QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ))} := by
  have hu : Continuous (fun x : Fin d → ℝ => Function.update v r x) := by fun_prop
  exact measurableSet_qfBound _
    ((continuous_split_offdiagGram.comp hu).sub continuous_const).measurable _

/-- Only the selected row varies. The original MP gate is retained. -/
noncomputable def conditionalExactReceiverEnergy {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (r : Fin m) (γ : ℝ) (z x : Fin d → ℝ) : ℝ :=
  if QFBound (offdiagGram (Function.update v r x) - (1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)) then
    (inverseCoordinateReceiver (Function.update v r x) r *ᵥ z) ⬝ᵥ
      (inverseCoordinateReceiver (Function.update v r x) r *ᵥ z)
  else 0

theorem conditionalExactReceiverEnergy_nonneg {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (r : Fin m) (γ : ℝ) (z x : Fin d → ℝ) :
    0 ≤ conditionalExactReceiverEnergy v r γ z x := by
  unfold conditionalExactReceiverEnergy
  split_ifs
  · simpa using dotProduct_star_self_nonneg (inverseCoordinateReceiver (Function.update v r x) r *ᵥ z)
  · rfl

theorem conditionalExactReceiverEnergy_measurable {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (r : Fin m) (γ : ℝ) (z : Fin d → ℝ) :
    Measurable (conditionalExactReceiverEnergy v r γ z) := by
  have hu : Continuous (fun x : Fin d → ℝ => Function.update v r x) := by fun_prop
  have hR := (measurable_split_inverseCoordinateReceiver r).comp hu.measurable
  have hE : Measurable (fun x : Fin d → ℝ =>
      (inverseCoordinateReceiver (Function.update v r x) r *ᵥ z) ⬝ᵥ
        (inverseCoordinateReceiver (Function.update v r x) r *ᵥ z)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  exact hE.ite (measurableSet_rowMPGate v r γ) measurable_const

theorem conditionalExactReceiverEnergy_le {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (r : Fin m) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (z x : Fin d → ℝ) :
    conditionalExactReceiverEnergy v r γ z x ≤
      10000 * physicalFeatureEnergy (leaveRowFeatureComplement v r) z x := by
  unfold conditionalExactReceiverEnergy
  split_ifs with hG
  · have hh := inverseCoordinateReceiver_mulVec_sq_le_leaveRowFeatureComplement
      (Function.update v r x) hγ hγ1 hG r z
    rw [leaveRowFeatureComplement_update] at hh
    have hf : offdiagFeature (Function.update v r x) r = SeedAlgebra.seedOffDiag (vecMulVec x x) := by
      unfold offdiagFeature
      rw [Function.update_self, offdiagProjection_apply]
    rw [hf] at hh
    exact hh
  · exact mul_nonneg (by norm_num) (physicalFeatureEnergy_nonneg _ _ _)

theorem conditionalExactReceiverEnergy_control {d m : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (r : Fin m) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (z : Fin d → ℝ) :
    Integrable (conditionalExactReceiverEnergy v r γ z) (gaussianPoint d) ∧
      (∫ x, conditionalExactReceiverEnergy v r γ z x ∂gaussianPoint d) ≤
        20000 / (d : ℝ) * (z ⬝ᵥ z) := by
  have hmajor := (integrable_physicalFeatureEnergy (leaveRowFeatureComplement v r) z).const_mul 10000
  have hpoint := conditionalExactReceiverEnergy_le v r hγ hγ1 z
  have hint : Integrable (conditionalExactReceiverEnergy v r γ z) (gaussianPoint d) := by
    apply hmajor.mono' (conditionalExactReceiverEnergy_measurable v r γ z).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (conditionalExactReceiverEnergy_nonneg v r γ z x)]
    exact hpoint x
  refine ⟨hint, ?_⟩
  have hh := integral_mono hint hmajor hpoint
  rw [integral_const_mul] at hh
  apply hh.trans
  have hm := integral_physicalFeatureEnergy_le hd (leaveRowFeatureComplement v r)
    (leaveRowFeatureComplement_frob_le v r) z
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10000)).trans_eq (by ring)

/-- Cubic or other same-row source weights can be included through a fourth moment.
No Gaussian integration by parts is performed on the MP indicator. -/
theorem conditionalExactReceiverEnergy_weighted_control {d m : ℕ} (hd : 0 < d)
    (v : Fin m → Fin d → ℝ) (r : Fin m) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (z : Fin d → ℝ) (p : (Fin d → ℝ) → ℝ)
    (hp : AEStronglyMeasurable p (gaussianPoint d))
    (hp4 : Integrable (fun x => p x ^ 4) (gaussianPoint d))
    {B : ℝ} (hB : 0 ≤ B) (hpm : (∫ x, p x ^ 4 ∂gaussianPoint d) ≤ B^2) :
    Integrable (fun x => p x ^ 2 * conditionalExactReceiverEnergy v r γ z x) (gaussianPoint d) ∧
      (∫ x, p x ^ 2 * conditionalExactReceiverEnergy v r γ z x ∂gaussianPoint d) ≤
        640000 / (d : ℝ) * B * (z ⬝ᵥ z) := by
  obtain ⟨hwi, hwm⟩ := physicalFeatureEnergy_weighted_control hd (leaveRowFeatureComplement v r)
    (leaveRowFeatureComplement_frob_le v r) z p hp hp4 hB hpm
  have hmajor := hwi.const_mul 10000
  have hpoint (x : Fin d → ℝ) :
      p x^2 * conditionalExactReceiverEnergy v r γ z x ≤
        10000 * (p x^2 * physicalFeatureEnergy (leaveRowFeatureComplement v r) z x) := by
    exact (mul_le_mul_of_nonneg_left (conditionalExactReceiverEnergy_le v r hγ hγ1 z x)
      (sq_nonneg _)).trans_eq (by ring)
  have hint : Integrable (fun x => p x^2 * conditionalExactReceiverEnergy v r γ z x)
      (gaussianPoint d) := by
    apply hmajor.mono' ((hp.pow 2).mul
      (conditionalExactReceiverEnergy_measurable v r γ z).aestronglyMeasurable)
    filter_upwards [] with x
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (conditionalExactReceiverEnergy_nonneg v r γ z x))]
    exact hpoint x
  refine ⟨hint, ?_⟩
  have hh := integral_mono hint hmajor hpoint
  rw [integral_const_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hwm (by norm_num : (0 : ℝ) ≤ 10000)).trans_eq (by ring))

end EllipsoidFitting.Graph.PhysicalReceiverMoments

end

/-! ## `geometric_mass_envelope` -/

section

open Matrix
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalCoarseEnvelope
open Quantitative ProperRecursion OriginalEstimatesProof

/-- Raising the available graph budget to `p-1` absorbs any source base whose
`p`th power is at most `27^(p-1)`. The statement is uniform in the source budget. -/
theorem source_coefficient_integer_power_le_original {N Dv q p : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 1 ≤ q) (hp : 2 ≤ p)
    (hbase : B ^ p ≤ (27 : ℝ) ^ (p - 1)) :
    A ^ p * (B ^ p) ^ Dv * (2 : ℝ) ^ N ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ)
        (rawVertexBudget N Dv) ^ (p - 1) := by
  let L : ℝ := 3 * rawCoefficientBudget N A
  have hL : 3 ≤ L := by
    dsimp [L, rawCoefficientBudget]
    have hh : 0 ≤ 144 * (N + 1 : ℝ) * A := by positivity
    linarith
  have hL1 : 1 ≤ L := by linarith
  have hAL : A ≤ L := by
    dsimp [L, rawCoefficientBudget]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hbD : B ^ p ≤ L ^ (3 * (p - 1)) := by
    calc B ^ p ≤ (27 : ℝ) ^ (p - 1) := hbase
      _ = (3 : ℝ) ^ (3 * (p - 1)) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL _
  have hbN : (2 : ℝ) ≤ L ^ (9 * (p - 1)) := by
    calc (2 : ℝ) ≤ L := by linarith
      _ = L ^ 1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hexp : p + 3 * (p - 1) * Dv + 9 * (p - 1) * N ≤
      3 * rawVertexBudget N Dv * (p - 1) := by
    unfold rawVertexBudget
    have : p ≤ 21 * (p - 1) := by omega
    nlinarith
  have hco : A ^ p * (B ^ p) ^ Dv * (2 : ℝ) ^ N ≤
      (L ^ (3 * rawVertexBudget N Dv)) ^ (p - 1) := by
    calc
      _ ≤ L ^ p * (L ^ (3 * (p - 1))) ^ Dv * (L ^ (9 * (p - 1))) ^ N := by
        gcongr
      _ = L ^ (p + 3 * (p - 1) * Dv + 9 * (p - 1) * N) := by
        simp only [← pow_mul, ← pow_add]
      _ ≤ L ^ (3 * rawVertexBudget N Dv * (p - 1)) :=
        pow_le_pow_right₀ hL1 hexp
      _ = _ := by rw [pow_mul]
  have hV : 1 ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  have hqV : (1 : ℝ) ≤ (q : ℝ) * (rawVertexBudget N Dv : ℝ) := by
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hVr : (1 : ℝ) ≤ rawVertexBudget N Dv := by exact_mod_cast hV
    nlinarith
  have hfactor : L ^ (3 * rawVertexBudget N Dv) ≤
      coefficientMomentFactor (rawCoefficientBudget N A) (q : ℝ) (rawVertexBudget N Dv) :=
    le_mul_of_one_le_right (pow_nonneg (by linarith) _) (one_le_pow₀ hqV)
  exact hco.trans (pow_le_pow_left₀ (by positivity) hfactor _)

/-- The original noise and a geometric tail absorb a source base approaching
`27`; its dimension decay approaches a half power. No dimension-budget or
source-dependent eventual threshold is needed. -/
theorem source_radius_le_original_noise_add_tail {d N Dv q p : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 1 ≤ q) (hp : 2 ≤ p)
    (hbase : B ^ p ≤ (27 : ℝ) ^ (p - 1)) :
    A * B ^ Dv * (d : ℝ) ^ (-((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ))) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 2 : ℝ) N := by
  let x := A * B ^ Dv * (d : ℝ) ^ (-((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ)))
  let y := rawGraphNoise d q N Dv A
  let t := (1 / 2 : ℝ) ^ N
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by
    dsimp [y, rawGraphNoise, coefficientMomentFactor, rawCoefficientBudget]
    positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdexp : ((d : ℝ) ^ (-((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ)))) ^ p =
      ((d : ℝ) ^ (-1 / 2 : ℝ)) ^ (p - 1) := by
    rw [← Real.rpow_mul_natCast hd, ← Real.rpow_mul_natCast hd]
    congr 1
    field_simp
  have hproduct : x ^ p * (2 : ℝ) ^ N ≤ y ^ (p - 1) := by
    have hc := mul_le_mul_of_nonneg_left
      (source_coefficient_integer_power_le_original (N := N) (Dv := Dv) hA hB hq hp hbase)
      (pow_nonneg (Real.rpow_nonneg hd (-1 / 2 : ℝ)) (p - 1))
    dsimp [x, y, rawGraphNoise]
    rw [mul_pow, mul_pow, hdexp, mul_pow]
    convert hc using 1
    ring
  have hpower : x ^ p ≤ y ^ (p - 1) * t := by
    dsimp [t]
    rw [div_pow, one_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)).mpr hproduct
  have hsum : x ^ p ≤ (y + t) ^ p := by
    calc x ^ p ≤ y ^ (p - 1) * t := hpower
      _ ≤ (y + t) ^ (p - 1) * (y + t) := by gcongr <;> linarith
      _ = (y + t) ^ p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hxsum : x ≤ y + t := by
    by_contra! h
    have := pow_lt_pow_left₀ h (add_nonneg hy ht) (by omega : p ≠ 0)
    linarith
  have htail : t ≤ tailEnvelope (1 / 2 : ℝ) N :=
    le_mul_of_one_le_left ht
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N))
  exact hxsum.trans (add_le_add le_rfl htail)

/-- A concrete allowance larger than the previous `4^Dv` scale. -/
theorem sixteen_source_radius_le_original_noise_add_tail {d N Dv q : ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A * (16 : ℝ) ^ Dv * (d : ℝ) ^ (-7 / 16 : ℝ) ≤
      rawGraphNoise d q N Dv A + tailEnvelope (1 / 2 : ℝ) N := by
  convert source_radius_le_original_noise_add_tail (d := d) (N := N) (Dv := Dv)
    (p := 8) hA (by norm_num : (0 : ℝ) ≤ 16) hq (by omega) (by norm_num) using 1; norm_num

/-- Fixed powers of the logarithmic cap fit in the spare decay between the
probabilistic `15/32` radius and the `7/16` budget envelope. -/
theorem polylog_sixteen_source_radius_le_original_noise_add_tail
    {d N Dv q K p : ℕ} {A κ : ℝ} (hd : 1 ≤ d) (hA : 0 ≤ A) (hq : 1 ≤ q)
    (hK : (K : ℝ) ≤ κ * Real.log d) (hp : p ≤ 312) :
    ((K : ℝ) + 3) ^ p * (A * (16 : ℝ) ^ Dv * (d : ℝ) ^ (-15 / 32 : ℝ)) ≤
      (10000 * max κ 0 + 3) ^ p *
        (rawGraphNoise d q N Dv A + tailEnvelope (1 / 2 : ℝ) N) := by
  have hx1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : (0 : ℝ) < d := by linarith
  have hp' : (p : ℝ) ≤ 312 := by exact_mod_cast hp
  have hcap := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (K : ℝ) + 3)
    (GeometricWord.add_three_le_mul_rpow_of_le_mul_log hd hK) p
  have hdecay : ((d : ℝ) ^ (1 / 10000 : ℝ)) ^ p * (d : ℝ) ^ (-15 / 32 : ℝ) ≤
      (d : ℝ) ^ (-7 / 16 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hconst : 0 ≤ (10000 * max κ 0 + 3) ^ p := by positivity
  calc
    _ ≤ ((10000 * max κ 0 + 3) * (d : ℝ) ^ (1 / 10000 : ℝ)) ^ p *
        (A * 16 ^ Dv * (d : ℝ) ^ (-15 / 32 : ℝ)) := by gcongr
    _ = (10000 * max κ 0 + 3) ^ p * (A * 16 ^ Dv *
        (((d : ℝ) ^ (1 / 10000 : ℝ)) ^ p * (d : ℝ) ^ (-15 / 32 : ℝ))) := by
          rw [mul_pow]
          ring
    _ ≤ (10000 * max κ 0 + 3) ^ p * (A * 16 ^ Dv * (d : ℝ) ^ (-7 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdecay (by positivity)) hconst
    _ ≤ _ := mul_le_mul_of_nonneg_left (sixteen_source_radius_le_original_noise_add_tail hA hq)
      hconst

end EllipsoidFitting.Graph.VerticalCoarseEnvelope

end
