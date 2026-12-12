import graph.coefficient_bounds
import graph.semicircle.recurrence
import graph.backtrack_leading_covariance
import graph.scalar.count_budget

/-!
# Window

This module collects the following parts, each in its own section:

- `prefix_polynomial_norm`: Operator-norm control of an actual unexpanded Chebyshev prefix
- `centering_moment_transfer`: Transfer from an uncentered collision moment to the centered residual
- `prefix_trace_domination`: Pointwise prefix norm moments dominated by an actual higher trace
- `window`: The fixed arity cost in the semicircle moment estimates
-/

/-! ## `prefix_polynomial_norm` -/

section

/-! # Operator-norm control of an actual unexpanded Chebyshev prefix -/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative

/-- This retains the cancellations inside the Chebyshev polynomial. -/
theorem norm_varianceChebyshev_one_aeval_le {d : ℕ} (Q : Mat d)
    (hQ : Q.IsSymm) (n : ℕ) :
    ‖aeval Q (varianceChebyshev 1 n)‖ ≤
      (n+1 : ℕ)*max 1 (‖Q‖/2)^((n+1)^2) := by
  by_cases hd : d = 0
  · subst d
    have hz : aeval Q (varianceChebyshev 1 n) = (0 : Mat 0) := Subsingleton.elim _ _
    rw [hz,norm_zero]
    positivity
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hsa : IsSelfAdjoint Q := (isHermitian_iff_isSymm.mpr hQ).isSelfAdjoint
  rw [← cfc_polynomial (varianceChebyshev 1 n) Q hsa]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hscalar := varianceChebyshev_one_polynomial_envelope n x
  have hnorm : |x| ≤ ‖Q‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
  apply hscalar.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (n+1))
  exact pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _))
    (max_le_max_left 1 (div_le_div_of_nonneg_right hnorm (by norm_num))) _

/-- Every prefix norm power is dominated by one actual higher matrix
norm power plus a constant, with polynomial degree (n+1)^2 p. -/
theorem norm_varianceChebyshev_one_aeval_pow_le {d : ℕ} (Q : Mat d)
    (hQ : Q.IsSymm) (n p : ℕ) :
    ‖aeval Q (varianceChebyshev 1 n)‖^p ≤
      ((n+1 : ℕ) : ℝ)^p*(1+(‖Q‖/2)^(((n+1)^2)*p)) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_varianceChebyshev_one_aeval_le Q hQ n) p
  apply h.trans
  rw [mul_pow,← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) p)
  by_cases hsmall : ‖Q‖/2 ≤ 1
  · rw [max_eq_left hsmall,one_pow]
    exact le_add_of_nonneg_right (pow_nonneg (div_nonneg (norm_nonneg _) (by norm_num)) _)
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hsmall))]
    exact le_add_of_nonneg_left (by norm_num)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `centering_moment_transfer` -/

section

/-!
# Transfer from an uncentered collision moment to the centered residual

At logarithmic trace order, the dimension factor in the operator-norm
centering inequality costs only a fixed multiplier of the moment radius.
The inputs here are explicit uncentered moments and the actual bias bound.
This lemma supplies neither of those graph estimates.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem centeredSemicircle_trace_moment_of_uncentered
    {d m q : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (hq : 0 < q) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hdim : (d : ℝ)+1 ≤ (2 : ℝ)^(2*q))
    (hbias : QFBound (semicircleBias d m f j) b)
    (hmom : (∫ v, (semicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*r^(2*q)) :
    (∫ v, (centeredSemicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(4*(r+b))^(2*q) := by
  have hbnorm : ‖semicircleBias d m f j‖ ≤ b := by
    have hh := norm_aeval_le_of_QFBound hbias (X : ℝ[X]) hb
      (fun x hx => by simpa only [Polynomial.eval_X] using abs_le.mpr hx)
    simpa only [aeval_X] using hh
  have hintR : Integrable (fun v : Fin m → Fin d → ℝ =>
      (semicircleError f j v^(2*q)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (fun a c => semicircleError_isPolyFn f j a c) (2*q)).integrable
  have hintZ := centeredSemicircleError_trace_integrable f j (2*q) (d := d) (m := m)
  have hpoint (v : Fin m → Fin d → ℝ) :
      (centeredSemicircleError f j v^(2*q)).trace ≤
        (d : ℝ)*(2 : ℝ)^(2*q)*((semicircleError f j v^(2*q)).trace+b^(2*q)) := by
    exact symmetric_trace_sub_even_le (semicircleError_isSymm f j v)
      (semicircleBias_isSymm d m f j) hq hbnorm
  have hsum : (d : ℝ)*r^(2*q)+b^(2*q) ≤ ((d : ℝ)+1)*(r+b)^(2*q) := by
    have hrp := pow_le_pow_left₀ hr (le_add_of_nonneg_right hb) (2*q)
    have hbp := pow_le_pow_left₀ hb (le_add_of_nonneg_left hr) (2*q)
    calc
      _ ≤ (d : ℝ)*(r+b)^(2*q)+(r+b)^(2*q) :=
        add_le_add (mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg d)) hbp
      _ = _ := by ring
  calc
    _ ≤ ∫ v, (d : ℝ)*(2 : ℝ)^(2*q)*
        ((semicircleError f j v^(2*q)).trace+b^(2*q)) ∂gaussianSample d m :=
      integral_mono hintZ ((hintR.add (integrable_const _)).const_mul _) hpoint
    _ = (d : ℝ)*(2 : ℝ)^(2*q)*
        ((∫ v, (semicircleError f j v^(2*q)).trace ∂gaussianSample d m)+b^(2*q)) := by
      rw [integral_const_mul,integral_add hintR (integrable_const _)]
      simp
    _ ≤ (d : ℝ)*(2 : ℝ)^(2*q)*((d : ℝ)*r^(2*q)+b^(2*q)) :=
      mul_le_mul_of_nonneg_left (add_le_add hmom le_rfl) (by positivity)
    _ ≤ (d : ℝ)*(2 : ℝ)^(2*q)*(((d : ℝ)+1)*(r+b)^(2*q)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (d : ℝ)*(2 : ℝ)^(2*q)*((2 : ℝ)^(2*q)*(r+b)^(2*q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdim (pow_nonneg (add_nonneg hr hb) _)) (by positivity)
    _ = _ := by rw [show (4 : ℝ) = 2*2 by norm_num,mul_pow,mul_pow]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `prefix_trace_domination` -/

section

/-! # Pointwise prefix norm moments dominated by an actual higher trace -/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative

/-- A scalar polynomial envelope gives an actual matrix trace majorant,
so the eventual prefix moment estimate uses a proved spectral moment. -/
theorem norm_varianceChebyshev_one_aeval_even_le_trace {d p : ℕ}
    (Q : Mat d) (hQ : Q.IsSymm) (n : ℕ) (hp : 0 < p) :
    ‖aeval Q (varianceChebyshev 1 n)‖^(2*p) ≤
      ((n+1 : ℕ) : ℝ)^(2*p)*
        (1+(Q^(2*(((n+1)^2)*p))).trace/(2 : ℝ)^(2*(((n+1)^2)*p))) := by
  have hbase := norm_varianceChebyshev_one_aeval_pow_le Q hQ n (2*p)
  have he : ((n+1)^2)*(2*p) = 2*(((n+1)^2)*p) := by ring
  rw [he,div_pow] at hbase
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (pow_nonneg (by norm_num) _)
  exact norm_even_le_symmetric_trace hQ (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) hp)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `window` -/

section

/-! # The fixed arity cost in the semicircle moment estimates

The hard estimates spend a specified multiple of the squared arity in the
exponent. The trace order still follows the original schedule and can be used
independently of the arity cap.
-/

open Filter Topology
namespace EllipsoidFitting.Graph
open Quantitative

/-- A common cap for the scalar bias and both random collision sectors. -/
structure SemicircleWindow where
  cap : ℕ → ℕ
  cost : ∀ᶠ d : ℕ in atTop, 2000000000 * ((cap d : ℝ) + 1)^2 ≤ Real.log (d : ℝ)

namespace SemicircleWindow

theorem eventual_cost (W : SemicircleWindow) {C : ℝ} (hC : C ≤ 2000000000) :
    ∀ᶠ d : ℕ in atTop, C * ((W.cap d : ℝ) + 1)^2 ≤ Real.log (d : ℝ) :=
  W.cost.mono fun _ hd => (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans hd

theorem exp_square_le_sqrt (W : SemicircleWindow) {C : ℝ} (hC : 0 ≤ C) (hlim : 2*C ≤ 2000000000) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≤ W.cap d,
      Real.exp (C * ((j : ℝ) + 1)^2) ≤ Real.sqrt d := by
  filter_upwards [W.eventual_cost hlim, eventually_gt_atTop (0 : ℕ)] with d hd hpos j hj
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ)+1)
    (add_le_add_left (Nat.cast_le.mpr hj : (j : ℝ) ≤ W.cap d) 1) 2
  have h := mul_le_mul_of_nonneg_left hpow hC
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast hpos : 0 < (d : ℝ))]
  exact Real.exp_le_exp.mpr (by linarith)

theorem le_twice_trace (W : SemicircleWindow) (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≤ W.cap d, j ≤ 2 * sharpenedTraceOrder ε d := by
  filter_upwards [W.eventual_cost (by norm_num : (1 : ℝ) ≤ 2000000000),
    eventually_sharpenedTraceOrder ε] with d hd ho j hj
  have hcap : (W.cap d : ℝ) ≤ Real.log (d : ℝ) := by nlinarith [sq_nonneg (W.cap d : ℝ)]
  have hq := mul_le_mul_of_nonneg_left ho.2.2.2.1
    (Nat.cast_nonneg (sharpenedTraceOrder ε d) : (0 : ℝ) ≤ sharpenedTraceOrder ε d)
  have hj' : (j : ℝ) ≤ W.cap d := by exact_mod_cast hj
  have h : (j : ℝ) ≤ 2*(sharpenedTraceOrder ε d : ℝ) := by
    linarith [ho.2.2.2.2, Nat.cast_nonneg (W.cap d : ℕ) (α := ℝ)]
  exact_mod_cast h

theorem large_noise (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ j ≤ W.cap d,
      Real.exp (10000 * (90000 * ((j : ℝ)+1)^2)) ≤ (d : ℝ) := by
  filter_upwards [W.exp_square_le_sqrt (C := 900000000) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with d hd hpos j hj
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hpos
  have hs : Real.sqrt (d : ℝ) ≤ d := (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  exact (by convert (hd j hj).trans hs using 2; ring)

end SemicircleWindow
end EllipsoidFitting.Graph

end
