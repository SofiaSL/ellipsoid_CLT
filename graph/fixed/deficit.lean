import graph.scalar.count_budget
import graph.norm.fixed_word
import graph.fixed.word
import graph.semicircle.window

/-!
# Deficit

This module collects the following parts, each in its own section:

- `deficit_fractional_excess`: A fixed fractional excess pays all coarse high-deficit factors
- `deficit_metadata_power`: Arbitrary fixed powers of actual fixed-word metadata are subdimension
- `deficit_high_tail_scale`: The actual high-deficit tail at its dimension-spent scale
- `deficit_high_tail_eventual`: Uniform actual high-deficit tails throughout the collision arity window
-/

/-! ## `deficit_fractional_excess` -/

section

/-! # A fixed fractional excess pays all coarse high-deficit factors -/

set_option maxRecDepth 4096
open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

/-- The high-deficit split has a fixed numerical reserve, independent of
all graph budgets and coefficients. -/
theorem fractional_excess_exp_scale {d B : ℝ} {q r j : ℕ}
    (hd : 1 ≤ d) (hB : 1 ≤ B) (hmeta : B^4000 ≤ d)
    (hexcess : 1001*q ≤ 1000*r)
    (hdegree : Real.exp (720000*((j : ℝ)+1)^2) ≤ Real.sqrt d) :
    Real.exp (180*(q : ℝ)*((j : ℝ)+1)^2)*(B/d)^r ≤ (1/d)^q := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hL : 0 ≤ Real.log d := Real.log_nonneg hd
  have hm := Real.log_le_log (pow_pos hB0 _) hmeta
  rw [Real.log_pow] at hm
  simp only [Nat.cast_ofNat] at hm
  have he := Real.log_le_log (Real.exp_pos _) hdegree
  rw [Real.log_exp,Real.log_sqrt hd0.le] at he
  have hqr : 4001*(q : ℝ) ≤ 3999*(r : ℝ) := by
    have hh : 4001*q ≤ 3999*r := by omega
    exact_mod_cast hh
  have hrlog := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  have hqlog := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hcompare := mul_nonneg (sub_nonneg.mpr hqr) hL
  have hqL := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) hL
  have hlog : 180*(q : ℝ)*((j : ℝ)+1)^2 +
      (r : ℝ)*(Real.log B-Real.log d) ≤ -(q : ℝ)*Real.log d := by
    nlinarith only [hrlog,hqlog,hcompare,hqL]
  have hr : Real.exp ((r : ℝ)*(Real.log B-Real.log d)) = (B/d)^r := by
    rw [Real.exp_nat_mul,Real.exp_sub,Real.exp_log hB0,Real.exp_log hd0]
  have hq : Real.exp (-(q : ℝ)*Real.log d) = (1/d)^q := by
    rw [show -(q : ℝ)*Real.log d = (q : ℝ)*(-Real.log d) by ring,
      Real.exp_nat_mul,Real.exp_neg,Real.exp_log hd0,one_div]
  rw [← hr,← Real.exp_add,← hq]
  exact Real.exp_le_exp.mpr hlog

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `deficit_metadata_power` -/

section

/-! # Arbitrary fixed powers of actual fixed-word metadata are subdimension -/

set_option maxRecDepth 4096
open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative

set_option exponentiation.threshold 1200 in
theorem eventually_fixedWordCoreBase_cost_power_le_at_window
    (ε : ℝ) (W : SemicircleWindow) (L : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ j D : ℕ, j ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ)^L ≤ d := by
  let B : ℕ := 2*1000^300
  have hB : 1 ≤ B := by
    have hp : 0 < 1000^300 := pow_pos (by decide : 0 < (1000 : ℕ)) 300
    dsimp only [B]
    omega
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (B : ℝ)^L) (pow_nonneg (Nat.cast_nonneg B) L) (600*L)
  filter_upwards [hcert,W.le_twice_trace ε]
    with d hmeta hlen j D hj hD
  let P : ℕ := (2*sharpenedTraceOrder ε d+1)*(D+1)
  let M : ℝ := (B : ℝ)^L*(P : ℝ)^(600*L)
  have hP : 1 ≤ P := Nat.succ_le_of_lt (by dsimp only [P]; positivity)
  have hM1 : 1 ≤ M := by
    dsimp only [M]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hB))
      (one_le_pow₀ (by exact_mod_cast hP))
  have hb : (fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ)^L ≤ M := by
    have hnat := fixedWordCoreBase_le_trace_pool (D := D) (hlen j hj)
    have hreal : (fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) : ℝ) ≤
        (B : ℝ)*(P : ℝ)^600 := by
      exact_mod_cast hnat
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hreal L).trans_eq
    rw [mul_pow,← pow_mul]
  have hm : (4*M)^100 ≤ (d : ℝ) := by
    simpa only [M,P,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hmeta D hD
  have hp : 4*M ≤ (4*M)^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*M)
      (by norm_num : 1 ≤ 100)
  exact hb.trans ((by linarith : M ≤ 4*M).trans (hp.trans hm))

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `deficit_high_tail_scale` -/

section

/-! # The actual high-deficit tail at its dimension-spent scale -/

set_option maxRecDepth 4096
open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CorePhysical

/-- Split the coefficient mass at one residual-copy length before raising
it to the full trace order. -/
theorem fixedWord_coefficient_copy_scale {K q j D : ℕ} (f : DerivationTree →₀ ℝ)
    (hf : Separated f) {γ A : ℝ} (hγ : 1/4 ≤ γ) (hvar : leadingVariance γ f = 1)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A) (hK : K ≤ j*(2*q)) :
    (4*finiteCoefficientL1 f)^K ≤
      ((max 1 A)^(3*D))^(2*q)*Real.exp (180*(q : ℝ)*((j : ℝ)+1)^2) := by
  let L := max 1 (finiteCoefficientL1 f)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hA1 : 1 ≤ (max 1 A)^(3*D) := one_le_pow₀ (le_max_left _ _)
  have hc : L^j ≤ (max 1 A)^(3*D)*Real.exp (85*((j : ℝ)+1)^2) := by
    by_cases h : finiteCoefficientL1 f ≤ 1
    · rw [show L = 1 from max_eq_left h,one_pow]
      exact one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_exp (by positivity))
    · rw [show L = finiteCoefficientL1 f from max_eq_right (by linarith)]
      exact NormalizedCoefficients.l1_pow_le_budget_mul_exp hf hγ hvar hsize hA j
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hp4 : (4 : ℝ)^j ≤ Real.exp (4*(j : ℝ)) := by
    calc
      _ ≤ (Real.exp 4)^j := pow_le_pow_left₀ (by norm_num) h4 j
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hcopy : (4*L)^j ≤ (max 1 A)^(3*D)*Real.exp (89*((j : ℝ)+1)^2) := by
    rw [mul_pow]
    calc
      _ ≤ Real.exp (4*(j : ℝ))*
          ((max 1 A)^(3*D)*Real.exp (85*((j : ℝ)+1)^2)) :=
        mul_le_mul hp4 hc (pow_nonneg hL0 j) (Real.exp_nonneg _)
      _ = (max 1 A)^(3*D)*Real.exp (4*(j : ℝ)+85*((j : ℝ)+1)^2) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])) (by positivity)
  calc
    _ ≤ (4*L)^K := pow_le_pow_left₀
      (mul_nonneg (by norm_num) (finiteCoefficientL1_nonneg f))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) K
    _ ≤ (4*L)^(j*(2*q)) := pow_le_pow_right₀ (by linarith) hK
    _ = ((4*L)^j)^(2*q) := pow_mul _ _ _
    _ ≤ ((max 1 A)^(3*D)*Real.exp (89*((j : ℝ)+1)^2))^(2*q) :=
      pow_le_pow_left₀ (pow_nonneg (mul_nonneg (by norm_num) hL0) j) hcopy _
    _ = ((max 1 A)^(3*D))^(2*q)*
        Real.exp ((2*q : ℕ)* (89*((j : ℝ)+1)^2)) := by rw [mul_pow,Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sq_nonneg ((j : ℝ)+1))]))
        (by positivity)

set_option exponentiation.threshold 600 in
/-- Actual, unmarked overlap fibers above a fixed fractional excess are
small enough for the collision radius. No original-word mass is assumed. -/
theorem actual_fixed_word_high_deficit_tail_scale {d m K q j D r N : ℕ}
    (hd : 0 < d) (hK : 0 < K) (hq : 0 < q) (hKj : K ≤ j*(2*q))
    (hexcess : 1001*q ≤ 1000*r) (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    {γ A : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (hvar : leadingVariance γ f = 1) (hA : finiteCoefficientL1 f ≤ A)
    (hsmall : (fixedWordCoreBase (K*D) : ℝ)/d ≤ 1/2)
    (hmeta : (fixedWordCoreBase (K*D) : ℝ)^4000 ≤ d)
    (hdegree : Real.exp (720000*((j : ℝ)+1)^2) ≤ Real.sqrt d) :
    (∑ δ ∈ Finset.Ico r N, actualDeficitCoefficientSum f d m K δ) ≤
      2*(d : ℝ)*((max 1 A)^(3*D))^(2*q)*(1/(d : ℝ))^q := by
  have hcost : ∀ t ∈ f.support, t.cost ≤ D := by
    intro t ht
    have hs := hsize t ht
    rw [Cactus.encode_vertexCount] at hs
    omega
  have htail := actualDeficitCoefficientSum_fixed_word_tail_le (N := N) hd hK
    (by omega : 0 < r) f hproper hcost hcal (by linarith) hγ1 hsmall
  have hcoeff := fixedWord_coefficient_copy_scale f hf hγ hvar hsize hA hKj
  have hB1 : (1 : ℝ) ≤ fixedWordCoreBase (K*D) := by
    have hp : 0 < fixedWordCoreBase (K*D) := by
      unfold fixedWordCoreBase
      exact Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) _)
    exact_mod_cast (show 1 ≤ fixedWordCoreBase (K*D) by omega)
  have hscale := fractional_excess_exp_scale (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)
    hB1 hmeta hexcess hdegree
  calc
    _ ≤ 2*(d : ℝ)*(((max 1 A)^(3*D))^(2*q)*
        Real.exp (180*(q : ℝ)*((j : ℝ)+1)^2))*
        ((fixedWordCoreBase (K*D) : ℝ)/d)^r := by
      apply htail.trans
      apply mul_le_mul_of_nonneg_right _
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)) r)
      exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = 2*(d : ℝ)*((max 1 A)^(3*D))^(2*q)*
        (Real.exp (180*(q : ℝ)*((j : ℝ)+1)^2)*((fixedWordCoreBase (K*D) : ℝ)/d)^r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `deficit_high_tail_eventual` -/

section

/-! # Uniform actual high-deficit tails throughout the collision arity window -/

open Filter Topology Asymptotics
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion NonnegativeMoments CorePhysical

/-- All polynomial and arity size certificates in the high-deficit estimate
hold uniformly at the actual trace order. -/
theorem eventually_actual_fixed_word_high_deficit_tail_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m K j D r N : ℕ) (γ A : ℝ)
      (f : DerivationTree →₀ ℝ),
      0 < K → K ≤ j*(2*sharpenedTraceOrder ε d) →
      j ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      1001*sharpenedTraceOrder ε d ≤ 1000*r →
      (m : ℝ)/(d : ℝ)^2 = γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      Separated f → leadingVariance γ f = 1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      (∑ δ ∈ Finset.Ico r N, actualDeficitCoefficientSum f d m K δ) ≤
        2*(d : ℝ)*((max 1 A)^(3*D))^(2*sharpenedTraceOrder ε d)*
          (1/(d : ℝ))^(sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_fixedWordCoreBase_cost_power_le_at_window ε W 4000,
    eventually_fixedWordCoreBase_norm_cost_small_at_window ε W,
    W.exp_square_le_sqrt (C := 720000) (by norm_num) (by norm_num),eventually_sharpenedTraceOrder ε]
    with d hmeta hsmall hdegree horder m K j D r N γ A f hK hKj hj hD
      hexcess hcal hγ hγ1 hf hvar hproper hsize hA
  have hb : (fixedWordCoreBase (K*D) : ℝ) ≤
      fixedWordCoreBase ((j*(2*sharpenedTraceOrder ε d))*D) := by
    exact_mod_cast fixedWordCoreBase_mono (Nat.mul_le_mul_right D hKj)
  exact actual_fixed_word_high_deficit_tail_scale horder.1 hK horder.2.1 hKj hexcess f
    hf hproper hsize hcal hγ hγ1 hvar hA
    ((div_le_div_of_nonneg_right hb (Nat.cast_nonneg d)).trans (hsmall j D hj hD))
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 4000).trans (hmeta j D hj hD))
    (hdegree j hj)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
