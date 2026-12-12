import graph.coefficient_bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import graph.terminal.metadata_smallness
import graph.norm.fixed_word
import graph.variance.one
import graph.semicircle.window

/-!
# Prefix

This module collects the following parts, each in its own section:

- `small_noise_scale`: Exact-radius prefix metadata is small throughout the small-noise regime
- `enlarged_metadata`: Polynomial metadata at the actual enlarged Chebyshev prefix order
- `small_noise_trace`: Actual enlarged prefix traces throughout the small-noise regime
-/

/-! ## `small_noise_scale` -/

section

/-! # Exact-radius prefix metadata is small throughout the small-noise regime -/

set_option maxRecDepth 4096
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The target noise already controls the tree entropy in an enlarged prefix
moment. A fixed reserve pays every polynomial metadata factor. -/
theorem prefix_small_noise_core_ratio {d H A : ℝ} {q D T : ℕ}
    (hd : 1 ≤ d) (hlog : 1000 ≤ Real.log d) (hH : 0 < H)
    (hmeta : H^1000 ≤ d) (hq : 1 ≤ q) (hD : 1 ≤ D) (hT : 3*T ≤ D)
    (hnoise : d^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D ≤
      d^(1/1000 : ℝ)) :
    H*(2 : ℝ)^(28*T)/d ≤ 1/4 := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hqd : (1 : ℝ) ≤ (q : ℝ)*D := one_le_mul_of_one_le_of_one_le hqR hDR
  have hqd2 : (1 : ℝ) ≤ ((q : ℝ)*D)^2 := one_le_pow₀ hqd
  have hA : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have hb : (3 : ℝ)^(3*D) ≤ (3*max 1 A)^(3*D) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hfactor : (3 : ℝ)^(3*D) ≤ coefficientMomentFactor (max 1 A) q D := by
    unfold coefficientMomentFactor
    exact hb.trans (le_mul_of_one_le_right (pow_nonneg (by positivity) _) hqd2)
  have he : Real.exp ((-1/2 : ℝ)*Real.log d+(3 : ℝ)*D*Real.log 3) ≤
      Real.exp ((1/1000 : ℝ)*Real.log d) := by
    calc
      _ = d^(-1/2 : ℝ)*(3 : ℝ)^(3*D) := by
        rw [Real.exp_add,Real.rpow_def_of_pos hd0]
        congr 1
        · congr 1
          ring
        · rw [show (3 : ℝ)*D*Real.log 3 = ((3*D : ℕ) : ℝ)*Real.log 3 by push_cast; ring,
            Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      _ ≤ d^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) q D :=
        mul_le_mul_of_nonneg_left hfactor (Real.rpow_nonneg hd0.le _)
      _ ≤ d^(1/1000 : ℝ) := hnoise
      _ = _ := by rw [Real.rpow_def_of_pos hd0]; congr 1; ring
  have hentropy : (6 : ℝ)*D*Real.log 3 ≤ (501/500 : ℝ)*Real.log d := by
    have hh := Real.exp_le_exp.mp he
    linarith
  have hm := Real.log_le_log (pow_pos hH _) hmeta
  rw [Real.log_pow] at hm
  simp only [Nat.cast_ofNat] at hm
  have hTreal : (3 : ℝ)*T ≤ D := by exact_mod_cast hT
  have htwo : Real.log 2 ≤ (139/200 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hthree : (219/200 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hcost : (28 : ℝ)*T*Real.log 2 ≤ (99/100 : ℝ)*(6*(D : ℝ)*Real.log 3) := by
    have h1 := mul_le_mul_of_nonneg_left htwo (by positivity : (0 : ℝ) ≤ 28*T)
    have h2 := mul_le_mul_of_nonneg_left hthree (by positivity : (0 : ℝ) ≤ D)
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D),
      (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hsum : Real.log H+(28 : ℝ)*T*Real.log 2-Real.log d ≤ -Real.log 4 := by
    have hfour : Real.log 4 ≤ (3 : ℝ) := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at hh
      exact hh
    linarith
  apply (Real.log_le_log_iff
    (div_pos (mul_pos hH (pow_pos (by norm_num : (0 : ℝ) < 2) _)) hd0)
    (by norm_num : (0 : ℝ) < 1/4)).mp
  rw [Real.log_div (by positivity) hd0.ne',Real.log_mul hH.ne' (by positivity),
    Real.log_pow,Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_one]
  push_cast
  simpa only [zero_sub] using hsum

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `enlarged_metadata` -/

section

/-! # Polynomial metadata at the actual enlarged Chebyshev prefix order -/

set_option maxRecDepth 4096
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

set_option exponentiation.threshold 2000 in
/-- Enlarging the trace order by the square of the permitted prefix arity
still gives a fixed polynomial of the original trace/vertex pool. -/
theorem terminalMetadataBase_prefix_le {j q D : ℕ} (hj : j ≤ 2*q) :
    terminalMetadataBase (4*q*(j+1)^2) D ≤
      (680*(5^241*3^96)*3^1000)*((2*q+1)*(D+1))^3000 := by
  let S := 2*q+1
  let P := S*(D+1)
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hjS : j+1 ≤ S := by dsimp only [S]; omega
  have hK : 4*q*(j+1)^2+1 ≤ 3*S^3 := by
    have hp := Nat.pow_le_pow_left hjS 2
    have hm := Nat.mul_le_mul (show 4*q ≤ 2*S by dsimp only [S]; omega) hp
    have hS3 : 1 ≤ S^3 := one_le_pow₀ hS
    nlinarith only [hm,hS3]
  have hDP : D+1 ≤ (D+1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ D+1)
      (by omega : 1 ≤ 3)
  have hpool : (4*q*(j+1)^2+1)*(D+1) ≤ 3*P^3 := by
    calc
      _ ≤ (3*S^3)*((D+1)^3) := Nat.mul_le_mul hK hDP
      _ = _ := by dsimp only [P]; rw [mul_pow]; ring
  unfold terminalMetadataBase
  calc
    _ ≤ (680*(5^241*3^96))*(3*P^3)^1000 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpool _)
    _ = (680*(5^241*3^96))*(3^1000*P^3000) := by
      rw [mul_pow,← pow_mul]
    _ = _ := (Nat.mul_assoc _ _ _).symm

set_option exponentiation.threshold 6000 in
/-- Every fixed metadata power is eventually paid at the actual enlarged
prefix order, uniformly in arity and original vertex budget. -/
theorem eventually_prefix_terminalMetadataBase_power_at_window
    (ε : ℝ) (W : SemicircleWindow) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j D : ℕ, j ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (terminalMetadataBase (4*sharpenedTraceOrder ε d*(j+1)^2) D : ℝ)^L ≤ d := by
  let B : ℕ := 680*(5^241*3^96)*3^1000
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by dsimp only [B]; positivity)
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (B : ℝ)^L) (pow_nonneg (Nat.cast_nonneg B) L) (3000*L)
  filter_upwards [hcert,W.le_twice_trace ε]
    with d hmeta hlen j D hj hD
  let P : ℕ := (2*sharpenedTraceOrder ε d+1)*(D+1)
  let M : ℝ := (B : ℝ)^L*(P : ℝ)^(3000*L)
  have hP : 1 ≤ P := Nat.succ_le_of_lt (by dsimp only [P]; positivity)
  have hM : 1 ≤ M := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hB)) (one_le_pow₀ (by exact_mod_cast hP))
  have hb : (terminalMetadataBase (4*sharpenedTraceOrder ε d*(j+1)^2) D : ℝ)^L ≤ M := by
    have hn := terminalMetadataBase_prefix_le (D := D) (hlen j hj)
    have hr : (terminalMetadataBase (4*sharpenedTraceOrder ε d*(j+1)^2) D : ℝ) ≤
        (B : ℝ)*(P : ℝ)^3000 := by exact_mod_cast hn
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hr L).trans_eq
    rw [mul_pow,← pow_mul]
  have hm : (4*M)^100 ≤ (d : ℝ) := by
    simpa only [M,P,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hmeta D hD
  have hp : 4*M ≤ (4*M)^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*M)
      (by norm_num : 1 ≤ 100)
  exact hb.trans ((by linarith : M ≤ 4*M).trans (hp.trans hm))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `small_noise_trace` -/

section

/-! # Actual enlarged prefix traces throughout the small-noise regime -/

open Filter Topology Asymptotics MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

/-- A scalar Chebyshev envelope and the preceding actual higher trace
control the prefix norm moment, with only a polynomial factor in arity. -/
theorem integral_prefix_norm_even_le_of_enlarged_trace {d m q n : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q)
    (htrace : (∫ v, (evaluate v f^(4*q*(n+1)^2)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(2 : ℝ)^(4*q*(n+1)^2)) :
    (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖^(4*q) ∂gaussianSample d m) ≤
      ((n+1 : ℕ) : ℝ)^(4*q)*(1+(d : ℝ)) := by
  have he : 2*((n+1)^2*(2*q)) = 4*q*(n+1)^2 := by ring
  have hpoint (v : Fin m → Fin d → ℝ) :=
    norm_varianceChebyshev_one_aeval_even_le_trace (evaluate v f) (evaluate_isSymm f v) n
      (show 0 < 2*q by omega)
  have hint : Integrable (fun v : Fin m → Fin d → ℝ =>
      (evaluate v f^(4*q*(n+1)^2)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (fun i l => evaluate_isPolyFn f i l) _).integrable
  have hb : (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖^(4*q)
      ∂gaussianSample d m) ≤
      ((n+1 : ℕ) : ℝ)^(4*q)*(1+
        (∫ v, (evaluate v f^(4*q*(n+1)^2)).trace ∂gaussianSample d m)/
          (2 : ℝ)^(4*q*(n+1)^2)) := by
    have hmajor : Integrable (fun v : Fin m → Fin d → ℝ =>
        1+(evaluate v f^(4*q*(n+1)^2)).trace/(2 : ℝ)^(4*q*(n+1)^2))
        (gaussianSample d m) := (integrable_const 1).add (hint.div_const _)
    calc
      _ ≤ ∫ v, ((n+1 : ℕ) : ℝ)^(4*q)*
          (1+(evaluate v f^(4*q*(n+1)^2)).trace/(2 : ℝ)^(4*q*(n+1)^2))
          ∂gaussianSample d m := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
          (hmajor.const_mul _)
        exact Filter.Eventually.of_forall (fun v => by
          change _ ≤ ((n+1 : ℕ) : ℝ)^(4*q)*
            (1+(evaluate v f^(4*q*(n+1)^2)).trace/(2 : ℝ)^(4*q*(n+1)^2))
          simpa only [he,show 2*(2*q)=4*q by omega] using hpoint v)
      _ = _ := by
        rw [integral_const_mul,integral_add (integrable_const 1) (hint.div_const _),integral_div]
        simp

  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply add_le_add_right
  exact (div_le_div_of_nonneg_right htrace (pow_nonneg (by norm_num) _)).trans_eq
    (mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
