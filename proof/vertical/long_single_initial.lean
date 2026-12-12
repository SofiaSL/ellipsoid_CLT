import definitions
import Mathlib.Analysis.Complex.ExponentialBounds
import proof.vertical.fresh_split_scalar

/-!
# Long single initial

This module collects the following parts, each in its own section:

- `long_single_initial_split_numeric`
- `long_single_initial_average_numeric`
- `long_single_initial_bad_majorant`
-/

/-! ## `long_single_initial_split_numeric` -/

section

open Filter
open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

/-- The proper-shape binary degree cost fits a quarter-power of the dimension
under the original logarithmic vertex budget. -/
theorem binaryDegreeCost_le {d : ℝ} {Dv : ℕ} (hd : 1 ≤ d)
    (hDv : (Dv : ℝ) ≤ Real.log d) :
    (2 : ℝ)^(Dv/3+2) ≤ 4*d^(1/4 : ℝ) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hpow : (2 : ℝ)^(Dv/3) ≤ d^(1/4 : ℝ) := by
    apply (Real.log_le_log_iff (pow_pos (by norm_num : (0 : ℝ)<2) _)
      (Real.rpow_pos_of_pos hd0 _)).mp
    rw [Real.log_pow,Real.log_rpow hd0]
    have htwo : Real.log 2 ≤ (3/4 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hdiv : ((Dv/3 : ℕ) : ℝ)*3 ≤ (Dv : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self Dv 3
    have hp := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (Dv/3) : (0 : ℝ) ≤ (Dv/3 : ℕ))
    nlinarith
  rw [pow_add]
  norm_num only [pow_two]
  nlinarith

theorem vertex_le_log_of_rawBudget {d : ℝ} {N Dv : ℕ}
    (hbudget : (rawVertexBudget N Dv : ℝ) ≤ Real.log d) :
    (Dv : ℝ) ≤ Real.log d := by
  have hV : Dv ≤ rawVertexBudget N Dv := by unfold rawVertexBudget; omega
  exact (show (Dv : ℝ) ≤ rawVertexBudget N Dv by exact_mod_cast hV).trans hbudget

theorem binaryDegreeCost_le_of_rawBudget {d : ℝ} {N Dv : ℕ} (hd : 1 ≤ d)
    (hbudget : (rawVertexBudget N Dv : ℝ) ≤ Real.log d) :
    (2 : ℝ)^(Dv/3+2) ≤ 4*d^(1/4 : ℝ) :=
  binaryDegreeCost_le hd (vertex_le_log_of_rawBudget hbudget)

/-- The explicit scaled receiver variance loses at most half a dimension
power to the binary degree cost. -/
theorem scaledMaskedVariance_le {d A : ℝ} {Dv : ℕ} (hd : 1 ≤ d) (hA : 0 ≤ A)
    (hDv : (Dv : ℝ) ≤ Real.log d) :
    40000*(8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv))^2*d^(-7/8 : ℝ) ≤
      (40000*32768^2)*(A*4^Dv)^2*d^(-3/8 : ℝ) := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hbin := binaryDegreeCost_le hd hDv
  have hscale : 8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv) ≤
      32768*(A*4^Dv)*d^(1/4 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hbin
      (show 0 ≤ 8192*A*4^Dv by positivity)
    nlinarith
  have hsquare := pow_le_pow_left₀ (show 0 ≤ 8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv) by positivity)
    hscale 2
  have hp : (d^(1/4 : ℝ))^2*d^(-7/8 : ℝ)=d^(-3/8 : ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd0.le,←Real.rpow_add hd0]
    norm_num
  calc
    _ ≤ 40000*(32768*(A*4^Dv)*d^(1/4 : ℝ))^2*d^(-7/8 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (by norm_num))
        (Real.rpow_nonneg hd0.le _)
    _ = (40000*32768^2)*(A*4^Dv)^2*((d^(1/4 : ℝ))^2*d^(-7/8 : ℝ)) := by ring
    _ = _ := by rw [hp]

/-- Exact cancellation of the source size in the order-32 radial trace bound. -/
theorem radial_order32_ratio {d F : ℝ} (hd : 0 < d) (hF : F ≠ 0) (C : ℝ) :
    d*(C*F^2*d^(-3/8 : ℝ))^32/(F*d^(-1/8 : ℝ))^64=C^32/d^3 := by
  have hp12 : (d^(-3/8 : ℝ))^32=(d^12)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
    norm_num only [show (-3/8 : ℝ)*(32 : ℕ) = -(12 : ℕ) by norm_num]
    simp only [Real.rpow_neg hd.le,Real.rpow_ofNat]
  have hp8 : (d^(-1/8 : ℝ))^64=(d^8)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
    norm_num only [show (-1/8 : ℝ)*(64 : ℕ) = -(8 : ℕ) by norm_num]
    simp only [Real.rpow_neg hd.le,Real.rpow_ofNat]
  rw [mul_pow,mul_pow,mul_pow,hp12,hp8,←pow_mul]
  norm_num only [show 2*32=64 by norm_num]
  field_simp

/-- A variance bound of size `C F² d^(-3/8)` gives cubic failure at the
threshold `F d^(-1/8)`, uniformly in the positive source size `F`. -/
theorem radial_order32_tail_le {d F U K C : ℝ}
    (hd : 0 < d) (hF : 0 < F) (hK : 0 ≤ K) (hU0 : 0 ≤ U)
    (hU : U ≤ C*F^2*d^(-3/8 : ℝ)) :
    d*(64*K*U)^32/(F*d^(-1/8 : ℝ))^64 ≤ (64*K*C)^32/d^3 := by
  have hh : 64*K*U ≤ (64*K*C)*F^2*d^(-3/8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hU (show 0 ≤ 64*K by positivity)
    nlinarith
  calc
    _ ≤ d*((64*K*C)*F^2*d^(-3/8 : ℝ))^32/(F*d^(-1/8 : ℝ))^64 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 32) hd.le)
        (by positivity)
    _ = _ := radial_order32_ratio hd hF.ne' _

theorem eventually_radial_order32_cubic_le_fraction (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, C^32/(d : ℝ)^3 ≤ 1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop (⌈c*C^32⌉₊+1)] with d hd
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hcd : c*C^32 ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c*C^32⌉₊ ≤ d))
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hc (pow_pos hdR 2))).mpr
  nlinarith [mul_le_mul_of_nonneg_right hcd (sq_nonneg (d : ℝ))]

/-- Uniform failure allocation for every source size and every variance
satisfying the dimension-decaying bound. -/
theorem eventually_radial_order32_tail_le_fraction (K C c : ℝ) (hK : 0 ≤ K)
    (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀F U : ℝ, 0 < F → 0 ≤ U →
      U ≤ C*F^2*(d : ℝ)^(-3/8 : ℝ) →
      (d : ℝ)*(64*K*U)^32/(F*(d : ℝ)^(-1/8 : ℝ))^64 ≤
        1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_radial_order32_cubic_le_fraction (64*K*C) c hc,
    eventually_ge_atTop (1 : ℕ)] with d htail hd F U hF hU0 hU
  exact (radial_order32_tail_le (by exact_mod_cast (by omega : 0< d)) hF hK hU0 hU).trans htail

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_average_numeric` -/

section

open Filter
open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

/-- The binary shape cost is absorbed by the paper's coarser degree factor,
without spending any dimension power or logarithmic budget. -/
theorem binaryInitialSourceSize_le (Dv : ℕ) (A : ℝ) (hA : 0≤ A) :
    (((2 : ℝ)^(Dv/3+2)*A)*4^Dv) ≤ 4*(A*8^Dv) := by
  have hp : (2 : ℝ)^(Dv/3)≤2^Dv :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self Dv 3)
  calc
    _ = (2 : ℝ)^(Dv/3)*(4*A*4^Dv) := by rw [pow_add];ring
    _ ≤ (2 : ℝ)^Dv*(4*A*4^Dv) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = 4*(A*8^Dv) := by rw [show (8 : ℝ)=2*4 by norm_num,mul_pow];ring

/-- Any fixed cubic failure coefficient fits an eventual inverse-square share. -/
theorem eventually_cubic_coefficient_le_fraction (C c : ℝ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop, C/(d : ℝ)^3 ≤ 1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop (⌈c*C⌉₊+1)] with d hd
  have hdpos : 0< d := by omega
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hdpos
  have hcd : c*C≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c*C⌉₊≤ d))
  apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos hc (pow_pos hdR 2))).mpr
  nlinarith [mul_le_mul_of_nonneg_right hcd (sq_nonneg (d : ℝ))]

/-- The64th good-part moment cancels the source size exactly at half radius. -/
theorem averaged_good64_tail_ratio {d F : ℝ} (hd : 0< d) (hF : 0< F) (C : ℝ) :
    (C*F^64/d^27)/(F*d^(-3/8 : ℝ)/2)^64 = (2^64*C)/d^3 := by
  have hp24 : (d^(-3/8 : ℝ))^64=(d^24)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hd.le]
    norm_num only [show (-3/8 : ℝ)*(64 : ℕ)= -(24 : ℕ) by norm_num]
    simp only [Real.rpow_neg hd.le,Real.rpow_ofNat]
  rw [div_pow,mul_pow,hp24]
  field_simp [hF.ne',hd.ne']

/-- The bad-part first moment loses only three eighths of a dimension power. -/
theorem averaged_bad1_tail_ratio {d F : ℝ} (hd : 0< d) (hF : 0< F) (C : ℝ) :
    (C*F*d^(-71/16 : ℝ))/(F*d^(-3/8 : ℝ)/2)=2*C*d^(-65/16 : ℝ) := by
  have hp : d^(-71/16 : ℝ)/d^(-3/8 : ℝ)=d^(-65/16 : ℝ) := by
    rw [←Real.rpow_sub hd]
    norm_num
  calc
    _ = 2*C*(d^(-71/16 : ℝ)/d^(-3/8 : ℝ)) := by
      field_simp [hF.ne',(Real.rpow_pos_of_pos hd (-3/8 : ℝ)).ne']
    _ = _ := by rw [hp]

/-- Uniform allocation for the averaged good part, for every positive source size. -/
theorem eventually_averaged_good64_tail_le_fraction (C c : ℝ) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop, ∀F : ℝ, 0< F →
      (C*F^64/(d : ℝ)^27)/(F*(d : ℝ)^(-3/8 : ℝ)/2)^64 ≤
        1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_cubic_coefficient_le_fraction (2^64*C) c hc,
    eventually_ge_atTop (1 : ℕ)] with d htail hd F hF
  rw [averaged_good64_tail_ratio (by exact_mod_cast (by omega : 0< d)) hF]
  exact htail

/-- Uniform allocation for the averaged MP-gated bad part. Its decay is
stronger than cubic, so the same elementary dimension cutoff suffices. -/
theorem eventually_averaged_bad1_tail_le_fraction (C c : ℝ) (hC : 0≤ C) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop, ∀F : ℝ, 0< F →
      (C*F*(d : ℝ)^(-71/16 : ℝ))/(F*(d : ℝ)^(-3/8 : ℝ)/2) ≤
        1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_cubic_coefficient_le_fraction (2*C) c hc,
    eventually_ge_atTop (1 : ℕ)] with d htail hd F hF
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ)< d := lt_of_lt_of_le zero_lt_one hd1
  rw [averaged_bad1_tail_ratio hdpos hF]
  calc
    _ ≤ 2*C*(d : ℝ)^(-3 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (-65/16 : ℝ)≤ -3)) (by positivity)
    _ = (2*C)/(d : ℝ)^3 := by
      simp only [Real.rpow_neg hdpos.le,Real.rpow_ofNat,div_eq_mul_inv]
    _ ≤ _ := htail

/-- Both averaging errors fit independent prescribed failure shares at the
same half-radius, uniformly in the positive source size. -/
theorem eventually_averaged_radial_tail_shares (Cg Cb c : ℝ) (hCb : 0≤ Cb) (hc : 0< c) :
    ∀ᶠ d : ℕ in atTop, ∀F : ℝ, 0< F →
      (Cg*F^64/(d : ℝ)^27)/(F*(d : ℝ)^(-3/8 : ℝ)/2)^64 ≤
          1/(c*(d : ℝ)^2) ∧
      (Cb*F*(d : ℝ)^(-71/16 : ℝ))/(F*(d : ℝ)^(-3/8 : ℝ)/2) ≤
          1/(c*(d : ℝ)^2) := by
  filter_upwards [eventually_averaged_good64_tail_le_fraction Cg c hc,
    eventually_averaged_bad1_tail_le_fraction Cb c hCb hc] with d hg hb F hF
  exact ⟨hg F hF,hb F hF⟩

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `long_single_initial_bad_majorant` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 10000

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.CorePhysical
  FreshBoundaryMetadata RadialCoefficientTransfer
variable {d m Dv T : ℕ}

/-- Exact dimension cancellation in the bad-variance scalar majorant. -/
theorem maskedBadMajorant_numeric_le {D F W G B C : ℝ}
    (hD : 0 < D) (_hF : 0 ≤ F) (hW : 0 < W) (hG : 0 ≤ G) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hWb : W*F ≤ 4*G) :
    (200*B*D)*(C*(W*F)^128/D^61)/(8192*(W*F)*D^(-7/16 : ℝ))^127 ≤
      (800*B*C/8192^127)*G*D^(-71/16 : ℝ) := by
  by_cases hFz : F = 0
  · simp only [hFz,mul_zero,zero_pow (by decide : 128 ≠ 0),zero_div]
    positivity
  have hWp : W ≠ 0 := hW.ne'
  have hDne : D ≠ 0 := hD.ne'
  have ht : D^(-7/16 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hpower : D^61*(D^(-7/16 : ℝ))^127 = D^(87/16 : ℝ) := by
    rw [←Real.rpow_natCast (D^(-7/16 : ℝ)) 127,←Real.rpow_mul hD.le]
    rw [←Real.rpow_natCast D 61,←Real.rpow_add hD]
    norm_num
  have hratio : D/(D^61*(D^(-7/16 : ℝ))^127) = D^(-71/16 : ℝ) := by
    rw [hpower]
    calc
      D/D^(87/16 : ℝ) = D^(1 : ℝ)/D^(87/16 : ℝ) := by rw [Real.rpow_one]
      _ = D^((1 : ℝ)-87/16) := (Real.rpow_sub hD _ _).symm
      _ = _ := by norm_num
  have he : (200*B*D)*(C*(W*F)^128/D^61)/(8192*(W*F)*D^(-7/16 : ℝ))^127 =
      (200*B*C/8192^127)*(W*F)*(D/(D^61*(D^(-7/16 : ℝ))^127)) := by
    simp only [mul_pow]
    field_simp [hFz,hWp,hDne,ht]
  rw [he,hratio]
  calc
    _ ≤ (200*B*C/8192^127)*(4*G)*D^(-71/16 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWb (by positivity)) (by positivity)
    _ = _ := by ring

/-- This global nonnegative majorant controls the bad-variance matrix part on
MP, while its scalar moment is integrated on the unrestricted Gaussian law. -/
noncomputable def maskedInitialFreshBadMajorant (H : FramedCombination)
    (b : Fin m → Bool) (B J : ℝ) (v : Fin m → Fin d → ℝ) : ℝ :=
  (200*B*(d : ℝ))*(maskedInitialFreshMaximum H b v)^128/J^127

theorem measurable_maskedInitialFreshBadMajorant (H : FramedCombination)
    (b : Fin m → Bool) (B J : ℝ) :
    Measurable (maskedInitialFreshBadMajorant (d:=d) H b B J) := by
  unfold maskedInitialFreshBadMajorant
  exact (measurable_const.mul ((measurable_maskedInitialFreshMaximum H b).pow_const 128)).div_const _

theorem maskedInitialFreshBadMajorant_nonneg (H : FramedCombination)
    (b : Fin m → Bool) {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (v : Fin m → Fin d → ℝ) :
    0 ≤ maskedInitialFreshBadMajorant H b B J v := by
  unfold maskedInitialFreshBadMajorant
  positivity

theorem integrable_maskedInitialFreshBadMajorant (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace) (b : Fin m → Bool) (B J : ℝ) :
    Integrable (maskedInitialFreshBadMajorant (d:=d) H b B J) (gaussianSample d m) :=
  ((integrable_maskedInitialFreshMaximum_pow128 hd H hH b).const_mul (200*B*(d : ℝ))).div_const (J^127)

/-- The binary source cost is absorbed by the original coarse source size,
retaining the sharper dimension exponent. The zero-source case is included. -/
theorem integral_maskedInitialFreshBadMajorant_le (hd : 0 < d)
    (H : FramedCombination) (hH : H ∈ horizontalSpace)
    (hsize : ∀τ ∈ H.support, τ.toShape.vertexCount ≤ Dv)
    {A γ B : ℝ} (hA : 0 ≤ A) (hL1 : finiteCoefficientL1 H ≤ A)
    (hγ1 : γ ≤ 3/4) (hcal : (m : ℝ)/(d : ℝ)^2 = γ/2)
    (hsmall : (2*(fixedWordCoreBase (128*(Dv+T+2)) : ℝ))/d ≤ 1/2)
    (hB : 0 ≤ B) (b : Fin m → Bool) :
    (∫v : Fin m → Fin d → ℝ, maskedInitialFreshBadMajorant H b B
      (8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)) v ∂gaussianSample d m) ≤
      (1600*B*(2056 : ℝ)^128/8192^127)*(A*8^Dv)*(d : ℝ)^(-71/16 : ℝ) := by
  let W : ℝ := (2 : ℝ)^(Dv/3+2)
  let F : ℝ := A*4^Dv
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmom := integral_maskedInitialFreshMaximum_pow128_le hd H hH hsize hA hL1 hγ1 hcal hsmall b
  have hWF : ((2 : ℝ)^(Dv/3+2)*A)*4^Dv = W*F := by dsimp [W,F]; ring
  have hG : 0 ≤ A*8^Dv := by positivity
  have hWb : W*F ≤ 4*(A*8^Dv) := by
    rw [←hWF]
    exact binaryInitialSourceSize_le Dv A hA
  rw [hWF] at hmom ⊢
  change (∫v : Fin m → Fin d → ℝ,
    (200*B*(d : ℝ))*(maskedInitialFreshMaximum H b v)^128/
      (8192*(W*F)*(d : ℝ)^(-7/16 : ℝ))^127 ∂gaussianSample d m) ≤ _
  rw [integral_div,integral_const_mul]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmom (by positivity)) (by positivity)).trans
  have hh := maskedBadMajorant_numeric_le hD hF hW hG hB
    (by positivity : 0 ≤ 2*(2056 : ℝ)^128) hWb
  convert hh using 1; ring

/-- Uniform eventual scalar majorant estimate under the original source and
calibration budget, before imposing the MP event in the matrix comparison. -/
theorem eventually_integral_maskedInitialFreshBadMajorant_le :
    ∀ᶠ d : ℕ in atTop, ∀(H : FramedCombination) (N Dv : ℕ) (A B : ℝ),
      HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ B →
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      ∀(m : ℕ) (γ : ℝ), (m : ℝ)/(d : ℝ)^2 = γ/2 → γ ≤ 3/4 →
      ∀b : Fin m → Bool,
      (∫v : Fin m → Fin d → ℝ, maskedInitialFreshBadMajorant H b B
        (8192*(((2 : ℝ)^(Dv/3+2)*A)*4^Dv)*(d : ℝ)^(-7/16 : ℝ)) v ∂gaussianSample d m) ≤
        (1600*B*(2056 : ℝ)^128/8192^127)*(A*8^Dv)*(d : ℝ)^(-71/16 : ℝ) := by
  filter_upwards [eventually_freshBoundary_metadata 0 (by norm_num)] with
    d hmeta H N Dv A B hH hA hB hbudget m γ hcal hγ1 b
  obtain ⟨hdpos,-,hsmall,-,-⟩ := hmeta N Dv hbudget
  exact integral_maskedInitialFreshBadMajorant_le hdpos H hH.1 hH.2.1 hA hH.2.2
    hγ1 hcal hsmall hB b

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end
