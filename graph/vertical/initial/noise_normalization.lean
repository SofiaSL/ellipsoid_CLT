import graph.vertical.initial.joint.metadata_margin
import graph.pointed_label_gluing
import graph.k2.graph_noise_allocation
import graph.coefficient_bounds

/-!
# Noise normalization

This module collects the following parts, each in its own section:

- `metadata_padding_margin`: Support-size summation and target padding cost no extra q powers
- `metadata_original_budget`: Returning the metadata bound to the unchanged original vertex budget
- `slice_address_margin`: The sharp address degree at the original source cutoff
- `slice_regime`: The initial minimal-slice series is geometric at the original cutoff
- `noise_normalization`: Normalizing the sharp initial-core bound to the original graph noise
-/

/-! ## `metadata_padding_margin` -/

section

/-! # Support-size summation and target padding cost no extra q powers

The number of possible support lengths is paid exponentially, as is the
empty padding symbol. Together with literal marks, refund metadata and the
copy-major support alphabet, these factors preserve the original source
27-power allowance and leave only a fixed local polynomial per excess.
This is a numerical alphabet estimate, not an assumed minimal-core count.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

theorem support_strata_and_padding_le (q r L : ℕ) (hL : L≤4*q+4*r) :
    (3*q+r+1)*2^L≤16^(2*q)*32^r := by
  have hs : 3*q+r+1≤4^(2*q)*2^r := by
    have hn : 3*q+r+1≤2^(3*q+r) := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc
      _≤2^(3*q+r) := hn
      _≤2^(2*(2*q)+r) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      _=4^(2*q)*2^r := by rw [pow_add,pow_mul];rfl
  have hp : (2 : ℕ)^L≤4^(2*q)*16^r := by
    have ht := BoundedTargetTape.two_pow_length_le_trace_excess q r L hL
    have h4 : (4 : ℕ)^(2*q)=16^q := by rw [pow_mul];rfl
    simpa only [h4] using ht
  calc
    _≤(4^(2*q)*2^r)*(4^(2*q)*16^r) := Nat.mul_le_mul hs hp
    _=(4^(2*q)*4^(2*q))*(2^r*16^r) := by ring
    _=16^(2*q)*32^r := by rw [←mul_pow,←mul_pow];norm_num

/-- The joint local factors, even after summing possible support sizes and
padding targets, are exponential per copy and polynomial per excess. -/
theorem joint_metadata_and_padding_le (q r M H Dv B L : ℕ)
    (hM : M≤ H) (hcap : M≤3*q+r) (hH : 3*H≤(2*q)*(Dv+2))
    (hB : Dv+2≤ B) (hL : L≤4*q+4*r) :
    (3*q+r+1)*2^L*((2*Dv+2)^(2*q)*3^(2*q)*(2^(2*q+M)*B^M)*
        (10590^M*17010^(H-M)))≤
      (768*474552)^(2*q)*27^((2*q)*B)*(64*B)^r := by
  have hs := support_strata_and_padding_le q r L hL
  have hm := joint_literal_support_row_constants_le q r M H Dv B hM hcap hH hB
  calc
    _≤(16^(2*q)*32^r)*((48*474552)^(2*q)*27^((2*q)*B)*(2*B)^r) :=
      Nat.mul_le_mul hs hm
    _=(16^(2*q)*(48*474552)^(2*q))*27^((2*q)*B)*(32^r*(2*B)^r) := by ring
    _=_ := by
      have hc : (16 : ℕ)^(2*q)*(48*474552)^(2*q)=(768*474552)^(2*q) := by
        rw [←mul_pow]
        norm_num
      have hr : (32 : ℕ)^r*(2*B)^r=(64*B)^r := by
        rw [←mul_pow]
        congr 1
        ring
      rw [hc,hr]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `metadata_original_budget` -/

section

/-! # Returning the metadata bound to the unchanged original vertex budget

The local row arithmetic uses V+2. Its two additional 27-powers per source
copy cost only the absolute factor729 per copy. For positive V, local row
indices V+2 are at most3V. Thus neither the original source cutoff V nor
the critical q-address degree is enlarged by the bookkeeping slack.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

theorem twenty_seven_budget_shift (K V : ℕ) :
    (27 : ℕ)^(K*(V+2))=729^K*27^(K*V) := by
  rw [Nat.mul_add,pow_add]
  have h729 : (27 : ℕ)^(K*2)=729^K := by rw [Nat.mul_comm K 2,pow_mul];rfl
  rw [h729]
  exact Nat.mul_comm _ _

/-- All local metadata, support-size summation and tape padding obey the
ORIGINAL V-vertex budget, with only absolute constants per source copy. -/
theorem joint_metadata_original_budget_le (q r M H V L : ℕ)
    (hM : M≤ H) (hcap : M≤3*q+r) (hH : 3*H≤(2*q)*(V+2))
    (hV : 1≤ V) (hL : L≤4*q+4*r) :
    (3*q+r+1)*2^L*((2*V+2)^(2*q)*3^(2*q)*(2^(2*q+M)*(V+2)^M)*
        (10590^M*17010^(H-M)))≤
      (729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r := by
  have hm := joint_metadata_and_padding_le q r M H V (V+2) L hM hcap hH (by omega) hL
  have hp : (64*(V+2))^r≤(192*V)^r := Nat.pow_le_pow_left (by omega) r
  calc
    _≤(768*474552)^(2*q)*27^((2*q)*(V+2))*(192*V)^r :=
      hm.trans (Nat.mul_le_mul_left _ hp)
    _=(729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r := by
      rw [twenty_seven_budget_shift]
      calc
        _=(729^(2*q)*(768*474552)^(2*q))*27^((2*q)*V)*(192*V)^r := by ring
        _=_ := by rw [←mul_pow]

/-- The corresponding literal address pool also changes by only an
absolute factor, not by an auxiliary cap/source cutoff. -/
theorem local_row_pool_le_original_budget (K V : ℕ) (hV : 1≤ V) :
    4*K*(V+2)≤12*K*V := by nlinarith

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `slice_address_margin` -/

section

/-! # The sharp address degree at the original source cutoff

The combined tape/packet degree at excess r is at most 4q+4r-2.
A literal address pool of at most 24qV therefore contributes baseline
(qV)^(4q), an absolute constant per copy, and one fixed polynomial per excess.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

noncomputable def minimalSliceCodeConstant : ℕ :=
  (729*(768*474552))*24^2

noncomputable def minimalSliceExcessPolynomial (q V : ℕ) : ℕ :=
  192*V*(24*q*V)^4

theorem minimalSliceCodeConstant_pos : 0 < minimalSliceCodeConstant := by
  norm_num [minimalSliceCodeConstant]

theorem minimalSliceExcessPolynomial_pos (q V : ℕ) (hq : 0< q) (hV : 0< V) :
    0 < minimalSliceExcessPolynomial q V := by
  unfold minimalSliceExcessPolynomial
  positivity

/-- The source cutoff and critical baseline q-degree are unchanged by
counting the full address pool. No auxiliary cap occurs in the bound. -/
theorem sharp_slice_address_margin (q r V C : ℕ) (hq : 0< q) (hV : 0< V) :
    C^(2*q)*27^((2*q)*V)*(192*V)^r*(24*q*V)^(4*q+4*r-2) ≤
      (C*24^2)^(2*q)*27^((2*q)*V)*(q*V)^(4*q)*
        (minimalSliceExcessPolynomial q V)^r := by
  have hU : 0<24*q*V := by positivity
  have hp : (24*q*V)^(4*q+4*r-2)≤(24*q*V)^(4*q+4*r) :=
    Nat.pow_le_pow_right hU (by omega)
  have hbase : (24*q*V)^(4*q)=((24^2)^(2*q))*(q*V)^(4*q) := by
    rw [show 24*q*V=24*(q*V) by ac_rfl,mul_pow]
    congr 1
    rw [←pow_mul]
    congr 1
    omega
  have hexc : (192*V)^r*(24*q*V)^(4*r)=
      (minimalSliceExcessPolynomial q V)^r := by
    simp only [minimalSliceExcessPolynomial,mul_pow,pow_mul]
  calc
    _≤ C^(2*q)*27^((2*q)*V)*(192*V)^r*(24*q*V)^(4*q+4*r) :=
      Nat.mul_le_mul_left _ hp
    _=(C*24^2)^(2*q)*27^((2*q)*V)*(q*V)^(4*q)*
        (minimalSliceExcessPolynomial q V)^r := by
      rw [pow_add,hbase,←hexc]
      simp only [mul_pow]
      ring

/-- The numerical metadata factor can be combined with the entire sharp
address contribution at the unchanged original vertex budget. -/
theorem joint_metadata_and_sharp_address_margin (q r M H V L : ℕ)
    (hq : 0< q) (hM : M≤ H) (hcap : M≤3*q+r)
    (hH : 3*H≤(2*q)*(V+2)) (hV : 1≤ V) (hL : L≤4*q+4*r) :
    ((3*q+r+1)*2^L*((2*V+2)^(2*q)*3^(2*q)*(2^(2*q+M)*(V+2)^M)*
        (10590^M*17010^(H-M))))*(24*q*V)^(4*q+4*r-2) ≤
      minimalSliceCodeConstant^(2*q)*27^((2*q)*V)*(q*V)^(4*q)*
        (minimalSliceExcessPolynomial q V)^r := by
  exact (Nat.mul_le_mul_right _
    (joint_metadata_original_budget_le q r M H V L hM hcap hH hV hL)).trans
      (sharp_slice_address_margin q r V (729*(768*474552)) hq (by omega))

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `slice_regime` -/

section

/-! # The initial minimal-slice series is geometric at the original cutoff

Both the excess growth polynomial and the literal occurrence-pool extension
condition are eventually paid by dimension, uniformly for V at most log d.
This uses the existing fixed polynomial metadata certificate. It does not
replace the original source cutoff by an auxiliary recurrence cap.
-/

open Filter
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open Quantitative

private def sliceRegimeCoefficient : ℕ := 2*192*24^4

private theorem sliceRegimeCoefficient_pos : 0< sliceRegimeCoefficient := by
  norm_num [sliceRegimeCoefficient]

private theorem minimalSliceExcessPolynomial_le_regime_pool (q V : ℕ) :
    2*minimalSliceExcessPolynomial q V ≤
      sliceRegimeCoefficient*((2*q+1)*(V+1))^5 := by
  let X := (2*q+1)*(V+1)
  have hQV : q*V ≤ X :=
    Nat.mul_le_mul (by omega : q ≤ 2*q+1) (by omega : V ≤ V+1)
  have hV : V ≤ X := by
    calc
      V ≤ V+1 := by omega
      _ = 1*(V+1) := (one_mul _).symm
      _ ≤ (2*q+1)*(V+1) := Nat.mul_le_mul_right _ (by omega : 1 ≤ 2*q+1)
  calc
    _ = sliceRegimeCoefficient*(V*(q*V)^4) := by
      unfold minimalSliceExcessPolynomial sliceRegimeCoefficient
      rw [show 24*q*V=24*(q*V) by ac_rfl, mul_pow]
      ac_rfl
    _ ≤ sliceRegimeCoefficient*(X*X^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hV (Nat.pow_le_pow_left hQV 4))
    _ = sliceRegimeCoefficient*X^5 :=
      congrArg (fun n => sliceRegimeCoefficient*n)
        ((mul_comm X (X^4)).trans (pow_succ X 4).symm)

private theorem initialOccurrenceCost_le_regime_pool (q V : ℕ) :
    16*(max 2 ((2*q)*(V+3)))^3 ≤
      sliceRegimeCoefficient*((2*q+1)*(V+1))^5 := by
  let X := (2*q+1)*(V+1)
  have hXpos : 0< X := by dsimp only [X]; positivity
  have hinner : (2*q)*(V+3) ≤ 3*X := by
    calc
      _ ≤ (2*q+1)*(3*(V+1)) :=
        Nat.mul_le_mul (by omega : 2*q ≤ 2*q+1) (by omega : V+3 ≤ 3*(V+1))
      _ = 3*X := by dsimp only [X]; ac_rfl
  have hmax : max 2 ((2*q)*(V+3)) ≤ 3*X := max_le (by omega) hinner
  calc
    _ ≤ 16*(3*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax 3)
    _ = 432*X^3 := by rw [mul_pow, ←mul_assoc]; norm_num
    _ ≤ sliceRegimeCoefficient*X^5 := Nat.mul_le_mul
      (by norm_num [sliceRegimeCoefficient])
      (Nat.pow_le_pow_right hXpos (by decide : 3 ≤ 5))

/-- One common eventual event supplies both the excess-series ratio and
actual quotient-extension size condition at the unchanged vertex cutoff. -/
theorem eventually_minimalSlice_regime (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ V : ℕ, (V : ℝ) ≤ Real.log (d : ℝ) →
      2*minimalSliceExcessPolynomial (sharpenedTraceOrder ε d) V ≤ d ∧
        16*(max 2 ((2*sharpenedTraceOrder ε d)*(V+3)))^3 ≤ d := by
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (sliceRegimeCoefficient : ℝ)) (Nat.cast_nonneg _) 5
  filter_upwards [hcert] with d hc V hV
  let q := sharpenedTraceOrder ε d
  let X := (2*q+1)*(V+1)
  let Y := sliceRegimeCoefficient*X^5
  have hcertV : (4*(Y : ℝ))^100 ≤ (d : ℝ) := by
    simpa only [Y, X, q, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] using hc V hV
  have hXpos : 0< X := by dsimp only [X]; positivity
  have hYpos : 0< Y := Nat.mul_pos sliceRegimeCoefficient_pos (Nat.pow_pos hXpos)
  have hYR : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hYpos)
  have hmono : 4*(Y : ℝ) ≤ (4*(Y : ℝ))^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*(Y : ℝ))
      (by norm_num : 1 ≤ 100)
  have hdimR : (Y : ℝ) ≤ (d : ℝ) := by linarith
  have hdim : Y ≤ d := by exact_mod_cast hdimR
  exact ⟨(minimalSliceExcessPolynomial_le_regime_pool q V).trans hdim,
    (initialOccurrenceCost_le_regime_pool q V).trans hdim⟩

theorem eventually_minimalSliceExcessPolynomial_twice_le_dimension (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ V : ℕ, (V : ℝ) ≤ Real.log (d : ℝ) →
      2*minimalSliceExcessPolynomial (sharpenedTraceOrder ε d) V ≤ d := by
  filter_upwards [eventually_minimalSlice_regime ε] with d hd V hV
  exact (hd V hV).1

theorem eventually_initialOccurrenceCost_le_dimension (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ V : ℕ, (V : ℝ) ≤ Real.log (d : ℝ) →
      16*(max 2 ((2*sharpenedTraceOrder ε d)*(V+3)))^3 ≤ d := by
  filter_upwards [eventually_minimalSlice_regime ε] with d hd V hV
  exact (hd V hV).2

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `noise_normalization` -/

section

/-! # Normalizing the sharp initial-core bound to the original graph noise

The original coefficient L1 is paid once per source copy. It fits the
original coefficientMomentFactor without changing the source vertex cutoff
or the baseline quadratic q factor in the radius.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

/-- Sector choices and the two geometric factors are absolute constants
per copy; all remaining coefficient factors keep their original budget. -/
theorem sharp_core_coefficient_envelope (q V : ℕ) (C L A : ℝ)
    (hq : 0< q) (hV : 1≤ V) (hC : 0≤ C) (hL : 0≤ L)
    (hA : 1≤ A) (hLA : L≤ A) :
    4*(5 : ℝ)^(2*q)*(C^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q))*L^(2*q) ≤
      (20*C*coefficientMomentFactor A (q : ℝ) V)^(2*q) := by
  have hfour : (4 : ℝ)≤4^(2*q) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤4)
      (by omega : 1≤2*q)
  have hAp : A≤ A^(3*V) := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by omega : 1≤3*V)
  have hLp : L^(2*q)≤(A^(3*V))^(2*q) :=
    pow_le_pow_left₀ hL (hLA.trans hAp) (2*q)
  have h27 : (27 : ℝ)^((2*q)*V)=((3 : ℝ)^(3*V))^(2*q) := by
    rw [show (27 : ℝ)=3^3 by norm_num,←pow_mul,←pow_mul]
    congr 1
    ring
  have hqpow : ((q : ℝ)*V)^(4*q)=(((q : ℝ)*V)^2)^(2*q) := by
    rw [←pow_mul]
    congr 1
    omega
  calc
    _≤4^(2*q)*(5 : ℝ)^(2*q)*
        (C^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q))*(A^(3*V))^(2*q) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfour (by positivity)) (by positivity)) hLp
        (pow_nonneg hL _) (by positivity)
    _=(20*C*coefficientMomentFactor A (q : ℝ) V)^(2*q) := by
      rw [h27,hqpow,coefficientMomentFactor]
      rw [show (20 : ℝ)=4*5 by norm_num]
      simp only [mul_pow]
      ring

/-- The exact d^(1-q) from the diagram normalization equals the even
moment of the required d^(-1/2) radius, with the leading trace dimension d. -/
theorem dimension_even_noise_identity (d q : ℕ) (hd : 0< d) :
    (d : ℝ)^(1-(q : ℤ))=(d : ℝ)*((d : ℝ)^(-1/2 : ℝ))^(2*q) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  rw [←Real.rpow_intCast]
  calc
    _=(d : ℝ)^(1+(-1/2 : ℝ)*(2*q : ℕ)) := by congr 1; push_cast; ring
    _=(d : ℝ)^((1 : ℝ))*(d : ℝ)^((-1/2 : ℝ)*(2*q : ℕ)) :=
      Real.rpow_add hdR _ _
    _=_ := by rw [Real.rpow_one,Real.rpow_mul_natCast hdR.le]

/-- This scalar comparison is the final normalization of the actual
initial graph moment, after its sharp finite code count is instantiated. -/
theorem sharp_initial_moment_noise_envelope (d q V : ℕ) (C L A : ℝ)
    (hd : 0< d) (hq : 0< q) (hV : 1≤ V) (hC : 0≤ C) (hL : 0≤ L)
    (hA : 1≤ A) (hLA : L≤ A) :
    4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*
        (C^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q))*L^(2*q) ≤
      (d : ℝ)*(20*C*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor A (q : ℝ) V))^(2*q) := by
  have hh := mul_le_mul_of_nonneg_left
    (sharp_core_coefficient_envelope q V C L A hq hV hC hL hA hLA)
    (zpow_nonneg (Nat.cast_nonneg d) (1-(q : ℤ)))
  calc
    _=(d : ℝ)^(1-(q : ℤ))*(4*(5 : ℝ)^(2*q)*
        (C^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q))*L^(2*q)) := by ring
    _≤(d : ℝ)^(1-(q : ℤ))*(20*C*coefficientMomentFactor A (q : ℝ) V)^(2*q) := hh
    _=_ := by rw [dimension_even_noise_identity d q hd,mul_pow];ring

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
