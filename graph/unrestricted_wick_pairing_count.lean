import graph.product_gaussian_polynomial_ibp
import quantitative.graph_degree_growth
import random_matrix.hermite_wick
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Unrestricted wick pairing count

This module collects the following parts, each in its own section:

- `spectral_limits`: Probability limits from the original graph moment estimate
- `uniform_nonideal`: Uniform nonideal bounds for quadratic graph-size budgets
- `unrestricted_wick_pairing_count`: Exact unrestricted four-slot Wick counts
-/

/-! ## `spectral_limits` -/

section

/-!
# Probability limits from the original graph moment estimate

The retained matrix has radius `2 + τ`, where `τ` is the degree-adjusted
spectral margin. The boundary uses its proved small variance. A single
polylogarithmic trace order (`sharpenedTraceOrder`, defined in `definitions.lean`) gives
vanishing failure probabilities for both.
-/

open Filter Topology Asymptotics MeasureTheory

namespace EllipsoidFitting.Quantitative

theorem eventually_sharpenedTraceOrder (η : ℝ) :
    ∀ᶠ d in atTop, 0 < d ∧ 0 < sharpenedTraceOrder η d ∧
      0 < degreeAdjustedMargin η d / 4 ∧ degreeAdjustedMargin η d ≤ 1 ∧
      2 * Real.log (d : ℝ) ≤
        (sharpenedTraceOrder η d : ℝ) * (degreeAdjustedMargin η d / 4) := by
  filter_upwards [eventually_degreeAdjustedOrder_spec η 1 (by norm_num)] with d hd
  refine ⟨hd.1, Nat.mul_pos (by norm_num) hd.2.1, div_pos hd.2.2.1 (by norm_num), hd.2.2.2.1, ?_⟩
  dsimp [sharpenedTraceOrder]
  push_cast
  nlinarith [hd.2.2.2.2]

/-- Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem sharpenedTraceOrder_isLittleO_log_cube (η : ℝ) :
    (fun d => (sharpenedTraceOrder η d : ℝ)) =o[atTop]
      (fun d => Real.log (d : ℝ) ^ 3) := by
  simpa only [sharpenedTraceOrder, Nat.cast_mul, Nat.cast_ofNat] using
    (degreeAdjustedOrder_isLittleO_log_cube η 1 (by norm_num)).const_mul_left 4

theorem tendsto_zero_of_le_dimension_inverse {F : ℕ → ENNReal}
    (hF : ∀ᶠ d in atTop, F d ≤ ENNReal.ofReal ((d : ℝ) ^ (-1 : ℝ))) :
    Tendsto F atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop)
  simp only [ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => zero_le)) hF

end EllipsoidFitting.Quantitative

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

/-- The original moment estimate and variance at most one imply the exact
spectral margin needed by the constructed positive activation.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem retained_spectral_failure_tendsto_zero (η : ℝ) (m : ℕ → ℕ)
    (f : ℕ → DerivationTree →₀ ℝ) (γ e : ℕ → ℝ)
    (hvar : ∀ᶠ d in atTop, leadingVariance (γ d) (f d) ≤ 1)
    (he0 : ∀ᶠ d in atTop, 0 ≤ e d)
    (he : e =o[atTop] degreeAdjustedMargin η)
    (hmom : ∀ᶠ d in atTop,
      (∫ v, (evaluate v (f d) ^ (2 * sharpenedTraceOrder η d)).trace
        ∂gaussianSample d (m d)) ≤
      d * (2 * Real.sqrt (leadingVariance (γ d) (f d)) + e d) ^
        (2 * sharpenedTraceOrder η d)) :
    Tendsto (fun d => gaussianSample d (m d)
      {v | ¬ QFBound (evaluate v (f d)) (2 + degreeAdjustedMargin η d)}) atTop (𝓝 0) := by
  apply tendsto_zero_of_le_dimension_inverse
  filter_upwards [eventually_sharpenedTraceOrder η, hvar, he0, hmom,
    he.def (by norm_num : (0 : ℝ) < 1 / 4)] with d hd hv he0d hm heD
  have hτ : 0 < degreeAdjustedMargin η d := by linarith [hd.2.2.1]
  have heD' : e d ≤ degreeAdjustedMargin η d / 4 := by
    simpa only [Real.norm_of_nonneg he0d, Real.norm_of_nonneg hτ.le,
      one_div, mul_comm, div_eq_mul_inv, one_mul] using heD
  have hs : Real.sqrt (leadingVariance (γ d) (f d)) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hv
  have hm' : (∫ v, (evaluate v (f d) ^ (2 * sharpenedTraceOrder η d)).trace
      ∂gaussianSample d (m d)) ≤
      d * (2 + degreeAdjustedMargin η d / 4) ^ (2 * sharpenedTraceOrder η d) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hbound := evaluate_trace_to_norm (a := 1) (f d) hd.1 hd.2.1
    (show 0 < 2 + degreeAdjustedMargin η d / 4 by positivity)
    hd.2.2.1 (show degreeAdjustedMargin η d / 4 ≤ 1 by linarith [hd.2.2.2.1])
    (by norm_num at hd ⊢; exact hd.2.2.2.2) hm'
  apply (measure_mono (fun v hvbad => ?_)).trans hbound
  intro hgood
  apply hvbad (hgood.mono ?_)
  have ht : degreeAdjustedMargin η d ^ 2 ≤ degreeAdjustedMargin η d := by
    nlinarith [hd.2.2.2.1]
  nlinarith

/-- The same trace order transfers any proved boundary variance bound.
Its radius is controlled separately by `boundaryRadius_isLittleO_slack`.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem boundary_spectral_failure_tendsto_zero (η : ℝ) (m : ℕ → ℕ)
    (f : ℕ → DerivationTree →₀ ℝ) (γ E e : ℕ → ℝ)
    (hvar : ∀ᶠ d in atTop, leadingVariance (γ d) (f d) ≤ E d)
    (hE : ∀ᶠ d in atTop, 0 ≤ E d) (he : ∀ᶠ d in atTop, 0 < e d)
    (hmom : ∀ᶠ d in atTop,
      (∫ v, (evaluate v (f d) ^ (2 * sharpenedTraceOrder η d)).trace
        ∂gaussianSample d (m d)) ≤
      d * (2 * Real.sqrt (leadingVariance (γ d) (f d)) + e d) ^
        (2 * sharpenedTraceOrder η d)) :
    Tendsto (fun d => gaussianSample d (m d)
      {v | ¬ QFBound (evaluate v (f d))
        (boundaryRadius (degreeAdjustedMargin η d / 4) (E d) (e d))}) atTop (𝓝 0) := by
  apply tendsto_zero_of_le_dimension_inverse
  filter_upwards [eventually_sharpenedTraceOrder η, hvar, hE, he, hmom]
    with d hd hv hEd hed hm
  exact evaluate_spectral_failure_of_variance_le (f d) (γ d) hv hEd hed hd.1 hd.2.1
    hd.2.2.1 (by linarith [hd.2.2.2.1]) (by norm_num at hd ⊢; exact hd.2.2.2.2) hm

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `uniform_nonideal` -/

section

/-!
# Uniform nonideal bounds for quadratic graph-size budgets

A nonideal factor of size `exp(O(N⁴)) · q²` with `N⁴ = o(log d)` and
`|q| ≤ log³ d` is, after the factor `d^(-1/2)`, negligible relative to the
spectral margin (`nonidealFactor_isLittleO_margin`). An exponential coefficient
budget in `K²`, a quadratic vertex budget, and any additional exponential
factor in `K²` still cost only `exp(O(K⁴))`. This includes the arity factors in
the original semicircle approximation.
-/

open Filter Topology Asymptotics

namespace EllipsoidFitting.Graph
open Quantitative

/-- If `N⁴ = o(log d)`, `|q| ≤ log³ d` and `F ≤ exp(C N⁴) q²`, then
`d^(-1/2) · F` is negligible relative to the spectral margin.

Paper: Quantitative-sharpening note §8: parameters. -/
theorem nonidealFactor_isLittleO_margin (η : ℝ)
    (C : ℝ) (N F q : ℕ → ℝ)
    (hN : (fun d => N d ^ 4) =o[atTop] (fun d => Real.log (d : ℝ)))
    (hF : ∀ᶠ d in atTop, 0 ≤ F d)
    (hbound : ∀ᶠ d in atTop, F d ≤ Real.exp (C * N d ^ 4) * q d ^ 2)
    (hq : ∀ᶠ d in atTop, |q d| ≤ Real.log (d : ℝ) ^ 3) :
    (fun d : ℕ => (d : ℝ) ^ (-1 / 2 : ℝ) * F d) =o[atTop] degreeAdjustedMargin η := by
  have hdom : (fun d : ℕ => (d : ℝ) ^ (-1 / 2 : ℝ) * F d) =O[atTop]
      nonidealEnvelope C 6 N := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [hF, hbound, hq, (eventually_ge_atTop 1 : ∀ᶠ d : ℕ in atTop, 1 ≤ d),
      tendsto_log_dimension.eventually_ge_atTop 0] with d hFd hbd hqd hd hld
    have hq2 : q d ^ 2 ≤ Real.log (d : ℝ) ^ 6 := by
      have h := pow_le_pow_left₀ (abs_nonneg (q d)) hqd 2
      simpa only [sq_abs, ← pow_mul] using h
    have he : 0 ≤ nonidealEnvelope C 6 N d := by
      unfold nonidealEnvelope
      exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hld _)
    simp only [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hFd)]
    rw [nonidealEnvelope_eq C 6 N (by omega : 0 < d)]
    have hp : F d ≤ Real.exp (C * N d ^ 4) * Real.log (d : ℝ) ^ (6 : ℝ) := by
      rw [Real.rpow_ofNat (Real.log (d : ℝ)) 6]
      exact hbd.trans (mul_le_mul_of_nonneg_left hq2 (Real.exp_nonneg _))
    calc
      _ ≤ (d : ℝ) ^ (-1 / 2 : ℝ) *
          (Real.exp (C * N d ^ 4) * Real.log (d : ℝ) ^ (6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      _ = _ := by ring
  exact hdom.trans_isLittleO (nonidealEnvelope_isLittleO_degreeAdjustedMargin η C 6 N hN)

/-- Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem coefficientMomentFactor_le_exponential {A q K c : ℝ} {Dv : ℕ}
    (hK : 1 ≤ K) (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hcoeff : A ≤ Real.exp (c * K ^ 2)) (hvertex : (Dv : ℝ) ≤ c * K ^ 2) :
    coefficientMomentFactor A q Dv ≤
      Real.exp (100 * (c + 1) ^ 2 * K ^ 4) * q ^ 2 := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hbase : 3 * A ≤ Real.exp ((c + 3) * K ^ 2) := by
    calc
      _ ≤ Real.exp 3 * Real.exp (c * K ^ 2) := mul_le_mul
        (by linarith [Real.add_one_le_exp 3]) hcoeff hA (Real.exp_nonneg _)
      _ = Real.exp (3 + c * K ^ 2) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hpow : (3 * A) ^ (3 * Dv) ≤
      Real.exp (((3 * Dv : ℕ) : ℝ) * ((c + 3) * K ^ 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hvp : (Dv : ℝ) ^ 2 ≤ Real.exp (2 * (Dv : ℝ)) := by
    calc
      _ ≤ (Real.exp (Dv : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Dv)
        (by linarith [Real.add_one_le_exp (Dv : ℝ)]) 2
      _ = _ := (Real.exp_nat_mul (Dv : ℝ) 2).symm
  have hK24 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have he : ((3 * Dv : ℕ) : ℝ) * ((c + 3) * K ^ 2) + 2 * Dv ≤
      100 * (c + 1) ^ 2 * K ^ 4 := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hvertex
      (show 0 ≤ 3 * (c + 3) * K ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hK24 (show 0 ≤ 2 * c by linarith)
    have h3 : 3 * c * (c + 3) + 2 * c ≤ 100 * (c + 1) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ K ^ 4 by positivity)
    nlinarith
  unfold coefficientMomentFactor
  rw [mul_pow q (Dv : ℝ) 2]
  calc
    _ ≤ Real.exp (((3 * Dv : ℕ) : ℝ) * ((c + 3) * K ^ 2)) *
        (q ^ 2 * Real.exp (2 * (Dv : ℝ))) := by gcongr
    _ = Real.exp (((3 * Dv : ℕ) : ℝ) * ((c + 3) * K ^ 2) + 2 * Dv) * q ^ 2 := by
      rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (sq_nonneg q)

theorem weighted_coefficientMomentFactor_le_exponential {A W q K c : ℝ} {Dv : ℕ}
    (hK : 1 ≤ K) (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hcoeff : A ≤ Real.exp (c * K ^ 2)) (hvertex : (Dv : ℝ) ≤ c * K ^ 2)
    (hweight : W ≤ Real.exp (c * K ^ 2)) :
    W * coefficientMomentFactor A q Dv ≤
      Real.exp ((100 * (c + 1) ^ 2 + c) * K ^ 4) * q ^ 2 := by
  calc
    _ ≤ Real.exp (c * K ^ 2) * (Real.exp (100 * (c + 1) ^ 2 * K ^ 4) * q ^ 2) :=
      mul_le_mul hweight (coefficientMomentFactor_le_exponential hK hc hA hcoeff hvertex)
        (coefficientMomentFactor_nonneg hA _) (Real.exp_nonneg _)
    _ = Real.exp (c * K ^ 2 + 100 * (c + 1) ^ 2 * K ^ 4) * q ^ 2 := by
      rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hK (by norm_num : 2 ≤ 4)) (show 0 ≤ c by linarith)
      nlinarith

end EllipsoidFitting.Graph

end

/-! ## `unrestricted_wick_pairing_count` -/

section

/-!
# Exact unrestricted four-slot Wick counts

The colors are injective here, so the different-color condition removes
only fixed points.  The proof counts genuine involutions by the checked
partner-deletion equivalence.  It does not use a pairing entropy premise.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

def unrestrictedPairingCount (n : ℕ) : ℕ :=
  Nat.doubleFactorial (2 * n - 1)

@[simp] theorem unrestrictedPairingCount_zero : unrestrictedPairingCount 0 = 1 := rfl

theorem unrestrictedPairingCount_succ (n : ℕ) :
    unrestrictedPairingCount (n + 1) = (2*n+1)*unrestrictedPairingCount n := by
  unfold unrestrictedPairingCount
  rw [show 2*(n+1)-1 = 2*n+1 by omega]
  exact Nat.doubleFactorial_add_one (2*n)

private theorem injectiveColor_partner_card {α ι : Type*} [Fintype α]
    (color : α → ι) (hc : Function.Injective color) (a : α) :
    Fintype.card {b : α // color b ≠ color a} = Fintype.card α - 1 := by
  classical
  let e : {b : α // color b ≠ color a} ≃ {b : α // b ≠ a} :=
    Equiv.subtypeEquivRight (fun b => not_congr hc.eq_iff)
  calc
    _ = Fintype.card {b : α // b ≠ a} := Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_subtype, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

theorem pairing_card_of_injective_color (n : ℕ) :
    ∀ (α ι : Type*) [Fintype α], Fintype.card α = 2*n →
      ∀ (color : α → ι), Function.Injective color →
        Nat.card (Pairing color) = unrestrictedPairingCount n := by
  induction n with
  | zero =>
      intro α ι _ hcard color _
      let : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨fun p q => Pairing.ext (fun x => isEmptyElim x)⟩, ?_⟩
      exact ⟨⟨Equiv.refl α, (fun x => isEmptyElim x), (fun x => isEmptyElim x)⟩⟩
  | succ n ih =>
      intro α ι _ hcard color hc
      classical
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      have hrem (b : {b : α // color b ≠ color a}) :
          Nat.card (Pairing (fun x : Remaining a b.val => color x)) =
            unrestrictedPairingCount n := by
        have hab : a ≠ b.val := fun h => b.property (congrArg color h.symm)
        apply ih (Remaining a b.val) ι
        · rw [card_remaining hab, hcard]
          omega
        · exact hc.comp Subtype.val_injective
      rw [card_eq_sum color a]
      simp_rw [hrem]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        injectiveColor_partner_card color hc a, hcard,
        unrestrictedPairingCount_succ]
      congr 1

/-- The actual number of unrestricted matchings on four slots per row,
with `s` middle rows and the two endpoint rows. -/
def middleRowPairingCount (s : ℕ) : ℕ :=
  unrestrictedPairingCount (2*(s+2))

theorem card_middleRowPairing (s : ℕ) :
    Nat.card (Pairing (fun a : Fin (4*(s+2)) => a)) = middleRowPairingCount s := by
  apply pairing_card_of_injective_color (2*(s+2)) (Fin (4*(s+2))) (Fin (4*(s+2)))
  · simp only [Fintype.card_fin]
    omega
  · exact Function.injective_id

@[simp] theorem middleRowPairingCount_one : middleRowPairingCount 1 = 10395 := by
  norm_num [middleRowPairingCount, unrestrictedPairingCount, Nat.doubleFactorial]

theorem middleRowPairingCount_succ (s : ℕ) :
    middleRowPairingCount (s+1) =
      (4*s+11)*(4*s+9)*middleRowPairingCount s := by
  unfold middleRowPairingCount
  rw [show 2*(s+1+2) = (2*(s+2)+1)+1 by omega,
    unrestrictedPairingCount_succ, unrestrictedPairingCount_succ]
  ring

end EllipsoidFitting.Graph.Wick

end
