import graph.offdiag.schur.source.fourth_energy
import graph.offdiag.schur.source.fixed_profile_inverse_bound
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.offdiag.schur.source.supported_terminal_layer
import graph.offdiag.schur.source.original_combination_inverse_moments
import graph.offdiag.schur.source.polynomial_energy_probability

/-!
# Energy all prefix probability

This module collects the following parts, each in its own section:

- `fourth_energy_dimension_room`
- `mean_energy_dimension_room`
- `combination_energy_probability`
- `energy_all_prefix_probability`: A real finite union over every shorter genuine inverse cap. The actual mean/fourth-energy moments fund its cardinality by q^8; no unchanged per-cap event is promoted to a joint event by a quantifier i
-/

/-! ## `fourth_energy_dimension_room` -/

section

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar
open InitialWrapHermite MPInverse HorizontalSpaceSupport

noncomputable def rowLogConstant (C0 : ℝ) : ℝ := 6937+3392*C0
noncomputable def addressLogConstant (C0 : ℝ) : ℝ :=
  (4 : ℝ)^1544*(rowLogConstant C0)^1930
noncomputable def ratioLogConstant (C0 : ℝ) : ℝ :=
  (17 : ℝ)^53*(4 : ℝ)^8*addressLogConstant C0*(8 : ℝ)^11*2

set_option exponentiation.threshold 3088 in
/-- The ACTUAL eight-copy degree cap is linear in log dimension. -/
theorem addressBase_at_degree_cap_le_log_power {L C0 : ℝ} (hL : 1  ≤  L) (_hC0 : 0  ≤  C0)
    {S M Dv : ℕ} (hM : (M : ℝ)  ≤  C0*L) (hDv : (Dv : ℝ)  ≤  L) (hS : S  ≤  8*Dv) :
    addressBase S (2*(S+8*M+8))  ≤  addressLogConstant C0*L^1930 := by
  have hL0 : 0  ≤  L := by linarith
  have hSlog : (S : ℝ)  ≤  8*L := by
    have hh : (S : ℝ)  ≤  8*(Dv : ℝ) := by exact_mod_cast hS
    linarith
  have hrow : ((rowPool S (2*(S+8*M+8))+1 : ℕ) : ℝ)  ≤  rowLogConstant C0*L := by
    unfold rowPool rowLogConstant
    push_cast
    nlinarith only [hSlog,hM,hL]
  have hrow4 : ((4*rowPool S (2*(S+8*M+8))+1 : ℕ) : ℝ)  ≤  4*rowLogConstant C0*L := by
    push_cast at hrow ⊢
    linarith
  unfold addressBase addressLogConstant
  calc
    _  ≤  (rowLogConstant C0*L)^386*(4*rowLogConstant C0*L)^1544 := by gcongr
    _ = _ := by ring

/-- Honest monotonicity only in the finite excess-address cap. This
never changes the source/profile factor baseline. -/
theorem ratio_mono_excess (S E F d : ℕ) (hEF : E  ≤  F) : ratio S E d  ≤  ratio S F d := by
  have hr : rowPool S E  ≤  rowPool S F := by unfold rowPool;omega
  have haddr : addressBase S E  ≤  addressBase S F := by
    have h1 : ((rowPool S E+1 : ℕ) : ℝ)  ≤  ((rowPool S F+1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : rowPool S E+1  ≤  rowPool S F+1)
    have h4 : ((4*rowPool S E+1 : ℕ) : ℝ)  ≤  ((4*rowPool S F+1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 4*rowPool S E+1  ≤  4*rowPool S F+1)
    unfold addressBase
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 386)
      (pow_le_pow_left₀ (by positivity) h4 1544) (by positivity) (by positivity)
  unfold ratio
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left haddr (by positivity)) (by positivity)) (by positivity)

/-- Explicit actual scalar room; its eventual threshold may depend on
kappa, while the fixed source-radius constant does not. Squaring removes
the square root honestly: the required decay is log^3860(d)/d. -/
theorem eventually_fourth_energy_ratio_small (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv S : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  →  S  ≤  8*Dv  → 
      ratio S (2*(S+8*mpLongInverseCap κ d N+8)) d  ≤  1/2 := by
  let C0 : ℝ:=κ+2
  let C : ℝ:=ratioLogConstant C0
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=3860)).const_mul_left (4*C^2)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_ge_atTop (1 : ℕ)] with d hs hl hd N Dv S hbudget hS
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd0 : 0  ≤  (d : ℝ) := hdpos.le
  have hL0 : 0  ≤  Real.log (d : ℝ) := by linarith
  have hdim : 4*C^2*Real.log (d : ℝ)^3860  ≤  (d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hd0] using hs)
  have hDv : (Dv : ℝ)  ≤  Real.log (d : ℝ) := by
    push_cast at hbudget
    linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hM := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have haddr := addressBase_at_degree_cap_le_log_power (C0:=C0) hl
    (by dsimp only [C0];linarith) hM hDv hS
  let E:=2*(S+8*mpLongInverseCap κ d N+8)
  let K : ℝ:=(17 : ℝ)^53*(4 : ℝ)^8*addressBase S E*(8 : ℝ)^11*2
  have hK0 : 0  ≤  K := by dsimp only [K,addressBase];positivity
  have hK : K  ≤  C*Real.log (d : ℝ)^1930 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haddr (by positivity : 0  ≤  (17 : ℝ)^53*(4 : ℝ)^8))
          (by positivity : 0  ≤  (8 : ℝ)^11)) (by norm_num : (0 : ℝ)  ≤  2)
    dsimp only [K,C,ratioLogConstant] at *
    nlinarith only [h]
  have hi : 0  ≤  (d : ℝ)⁻¹ := inv_nonneg.mpr hd0
  have hsq : (ratio S E d)^2  ≤  C^2*Real.log (d : ℝ)^3860/(d : ℝ) := by
    have hh := pow_le_pow_left₀ hK0 hK 2
    have he : ratio S E d=Real.sqrt ((d : ℝ)⁻¹)*K := by
      dsimp only [ratio,K]
      ring
    rw [he,mul_pow,Real.sq_sqrt hi]
    calc
      _  ≤  (d : ℝ)⁻¹*(C*Real.log (d : ℝ)^1930)^2 := mul_le_mul_of_nonneg_left hh hi
      _ = _ := by rw [div_eq_mul_inv];ring
  have hpaid : C^2*Real.log (d : ℝ)^3860/(d : ℝ)  ≤  (1 : ℝ)/4 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith only [hdim]
  have hr : 0  ≤  ratio S E d := by unfold ratio addressBase;positivity
  have h := hsq.trans hpaid
  change ratio S E d  ≤  1/2
  nlinarith only [h,hr]

/-- This is the requested original SOURCE version. Its square bound is
derived from genuine ProperHorizontalShape.vertexCount=3*squares+1. -/
theorem eventually_actual_fourth_energy_ratio_small (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,∀ τ : Copy (Fin 4)  →  FramedShape,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      (∀i,ProperHorizontalShape (τ i))  →  (∀i,(τ i).toShape.vertexCount  ≤  Dv)  → 
      ratio (∑i : Copy (Fin 4),(τ i).squares)
        (2*((∑i : Copy (Fin 4),(τ i).squares)+8*mpLongInverseCap κ d N+8)) d  ≤  1/2 := by
  filter_upwards [eventually_fourth_energy_ratio_small κ hκ] with d hd N Dv τ hbudget hshape hDv
  have hb := actual_eight_source_square_budget τ hshape Dv hDv
  exact hd N Dv (∑i : Copy (Fin 4),(τ i).squares) hbudget (by omega)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.FourthScalar

end

/-! ## `mean_energy_dimension_room` -/

section

open Filter Topology
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar
open InitialWrapHermite MPInverse HorizontalSpaceSupport

/-- Only the dimension-room ratio is compared with the fourth-energy
ratio. The actual mean baseline and its two-source profile powers stay. -/
theorem ratio_le_fourth_ratio (S E F d : ℕ) (hd : 1  ≤  d) (hEF : E  ≤  F) :
    ratio S E d  ≤  FourthScalar.ratio S F d := by
  have hdR : (1 : ℝ)  ≤  d := by exact_mod_cast hd
  have hi0 : 0  ≤  (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  have hi1 : (d : ℝ)⁻¹  ≤  1 := inv_le_one_of_one_le₀ hdR
  have hs : (d : ℝ)⁻¹  ≤  Real.sqrt ((d : ℝ)⁻¹) := by
    apply (sq_le_sq₀ hi0 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hi0]
    nlinarith only [mul_nonneg hi0 (sub_nonneg.mpr hi1)]
  have hr : rowPool S E  ≤  FourthScalar.rowPool S F := by
    unfold rowPool FourthScalar.rowPool
    omega
  have haddr : addressBase S E  ≤  FourthScalar.addressBase S F := by
    have h1 : ((rowPool S E+1 : ℕ) : ℝ)  ≤  ((FourthScalar.rowPool S F+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hr 1
    have h4 : ((4*rowPool S E+1 : ℕ) : ℝ)  ≤  ((4*FourthScalar.rowPool S F+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 4*rowPool S E+1  ≤  4*FourthScalar.rowPool S F+1 by omega)
    unfold addressBase FourthScalar.addressBase
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 386)
      (pow_le_pow_left₀ (by positivity) h4 1544) (by positivity) (by positivity)
  have hdim : (d : ℝ)⁻¹*(17 : ℝ)^53*(16 : ℝ)^2  ≤ 
      Real.sqrt ((d : ℝ)⁻¹)*(17 : ℝ)^53*(4 : ℝ)^8 := by
    calc
      _  ≤  Real.sqrt ((d : ℝ)⁻¹)*(17 : ℝ)^53*(16 : ℝ)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
      _  ≤  _ := mul_le_mul_of_nonneg_left
        (by norm_num : (16 : ℝ)^2  ≤  (4 : ℝ)^8) (by positivity)
  have hp := mul_le_mul hdim haddr
    (by unfold addressBase;positivity) (by positivity)
  unfold ratio FourthScalar.ratio
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity)) (by norm_num)

/-- The strict generic fourth-energy threshold also pays the smaller
mean ratio at every actual dirty cap M below the original long cap. -/
theorem eventually_mean_energy_ratio_small (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv S M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  →  S  ≤  2*Dv  → 
      M  ≤  mpLongInverseCap κ d N  → 
      ratio S (2*(S+2*M+2)) d  ≤  1/2 := by
  filter_upwards [FourthScalar.eventually_fourth_energy_ratio_small κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hroom hd N Dv S M hbudget hS hM
  have hE : 2*(S+2*M+2)  ≤  2*(S+8*mpLongInverseCap κ d N+8) := by omega
  exact (ratio_le_fourth_ratio S _ _ d hd hE).trans
    (hroom N Dv S hbudget (by omega))

/-- Actual two-source geometry supplies S from the true original vertex
budget. No eight-source family or surplus invariance is introduced. -/
theorem eventually_actual_mean_energy_ratio_small (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv M : ℕ,∀ τ : Copy (Fin 1)  →  FramedShape,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      (∀i,ProperHorizontalShape (τ i))  →  (∀i,(τ i).toShape.vertexCount  ≤  Dv)  → 
      M  ≤  mpLongInverseCap κ d N  → 
      ratio (∑i : Copy (Fin 1),(τ i).squares)
        (2*((∑i : Copy (Fin 1),(τ i).squares)+2*M+2)) d  ≤  1/2 := by
  filter_upwards [eventually_mean_energy_ratio_small κ hκ] with d hroom N Dv M τ hbudget hshape hDv hM
  have hb := actual_two_source_square_budget τ hshape Dv hDv
  exact hroom N Dv (∑i : Copy (Fin 1),(τ i).squares) M hbudget (by omega) hM

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.MeanScalar

end

/-! ## `combination_energy_probability` -/

section

open Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability
open Combination ProperRecursion MPInverse HorizontalSpaceSupport

/-- The original-source radius has no logarithmic trace-order factor. -/
noncomputable def originalSourceEnergyRadius (A : ℝ) (Dv : ℕ) : ℝ :=
  FourthScalar.sourceRadiusConstant*A*(27 : ℝ)^Dv*(Dv : ℝ)^2

theorem originalSourceEnergyRadius_nonneg {A : ℝ} (hA : 0  ≤  A) (Dv : ℕ) :
    0  ≤  originalSourceEnergyRadius A Dv := by
  unfold originalSourceEnergyRadius FourthScalar.sourceRadiusConstant
  positivity

/-- Both moments are evaluated on the literal inverse polynomial and the
original finite source H. The only eventual premises are the numerical
room estimates already proved at the genuine logarithmic cap. -/
theorem eventually_combination_inverseEnergy_failure_le (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H ∈ horizontalSpace  →  (∀ τ ∈ H.support, τ.toShape.vertexCount  ≤  Dv)  → 
      finiteCoefficientL1 H  ≤  A  → 
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      M  ≤  mpLongInverseCap κ d N  → 
      ∀ (m : ℕ) (γ : ℝ), 0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  → 
      1/4  ≤  γ  →  γ  ≤  3/4  → 
      gaussianSample d m {v | 9*(originalSourceEnergyRadius A Dv)^2 <
        combinationEnergy H (mpInversePolynomial γ M) v}  ≤ 
        ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) := by
  filter_upwards [FourthScalar.eventually_fourth_energy_ratio_small κ hκ,
    MeanScalar.eventually_mean_energy_ratio_small κ hκ,
    eventually_ge_atTop (2000 : ℕ)]
    with d hfourthRoom hmeanRoom hd H N Dv M A hH hsize hA hbudget hM m γ hm hcal hγ0 hγ1
  have hproper : ∀ τ ∈ H.support, ProperHorizontalShape τ := horizontalSpace_support hH
  have hroom4 : ∀ S : ℕ, S  ≤  8*Dv  → 
      FourthScalar.ratio S (2*(S+8*M+8)) d  ≤  1/2 := by
    intro S hS
    exact (FourthScalar.ratio_mono_excess S _ _ d (by omega)).trans
      (hfourthRoom N Dv S hbudget hS)
  have hroom1 : ∀ S : ℕ, S  ≤  2*Dv  → 
      MeanScalar.ratio S (2*(S+2*M+2)) d  ≤  1/2 := by
    intro S hS
    exact hmeanRoom N Dv S M hbudget hS hM
  have hmean := integral_combination_inverseEnergy_mean_le
    H Dv d m M A γ hproper hsize hA hd hm hcal hγ0 hγ1 hroom1
  have hfourth := integral_combination_inverseEnergy_centered_fourth_le
    H Dv d m M A γ hproper hsize hA hd hm hcal hγ0 hγ1 hroom4
  exact polynomial_energy_failure_le_from_mean_and_fourth
    (combinationEnergy H (mpInversePolynomial γ M))
    (combinationEnergy_isPolyFn H _ (by omega))
    (combinationEnergy_nonneg H _)
    (originalSourceEnergyRadius_nonneg ((finiteCoefficientL1_nonneg H).trans hA) Dv)
    hmean hfourth

/-- A source-vector norm event at every actual shorter cap. Its failure
budget is obtained from the actual Gaussian energy moments, including the
zero-source case; no extra positivity of A is imposed. -/
theorem eventually_combination_inverseEnergy_sqrt_failure_le (κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H ∈ horizontalSpace  →  (∀ τ ∈ H.support, τ.toShape.vertexCount  ≤  Dv)  → 
      finiteCoefficientL1 H  ≤  A  → 
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      M  ≤  mpLongInverseCap κ d N  → 
      ∀ (m : ℕ) (γ : ℝ), 0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  → 
      1/4  ≤  γ  →  γ  ≤  3/4  → 
      gaussianSample d m {v | ¬Real.sqrt
        (combinationEnergy H (mpInversePolynomial γ M) v)  ≤ 
        3*originalSourceEnergyRadius A Dv}  ≤ 
        ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) := by
  filter_upwards [eventually_combination_inverseEnergy_failure_le κ hκ]
    with d hbound H N Dv M A hH hsize hA hbudget hM m γ hm hcal hγ0 hγ1
  have hB := originalSourceEnergyRadius_nonneg ((finiteCoefficientL1_nonneg H).trans hA) Dv
  apply le_trans (measure_mono (show
      {v : Fin m  →  Fin d  →  ℝ | ¬Real.sqrt
        (combinationEnergy H (mpInversePolynomial γ M) v)  ≤ 
        3*originalSourceEnergyRadius A Dv} ⊆
      {v | 9*(originalSourceEnergyRadius A Dv)^2 <
        combinationEnergy H (mpInversePolynomial γ M) v} from ?_))
    (hbound H N Dv M A hH hsize hA hbudget hM m γ hm hcal hγ0 hγ1)
  intro v (hv : ¬Real.sqrt (combinationEnergy H (mpInversePolynomial γ M) v)  ≤
    3*originalSourceEnergyRadius A Dv)
  show 9*(originalSourceEnergyRadius A Dv)^2 < combinationEnergy H (mpInversePolynomial γ M) v
  by_contra hle
  have hle' : combinationEnergy H (mpInversePolynomial γ M) v ≤
      9*(originalSourceEnergyRadius A Dv)^2 := le_of_not_gt hle
  apply hv
  apply (Real.sqrt_le_left (by positivity : 0  ≤  3*originalSourceEnergyRadius A Dv)).mpr
  nlinarith only [hle']

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability

end

/-! ## `energy_all_prefix_probability` -/

section

/-! A real finite union over every shorter genuine inverse cap. The
actual mean/fourth-energy moments fund its cardinality by q^8; no unchanged
per-cap event is promoted to a joint event by a quantifier interchange. -/
open Matrix MeasureTheory Polynomial Filter Topology
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability
open Combination ProperRecursion MPInverse HorizontalSpaceSupport Quantitative
variable {d m : ℕ}

private theorem energy_order_scaled_failure_le
    (U : (Fin m → Fin d → ℝ) → ℝ) (hpoly : IsPolyFn U) (hU : ∀v,0  ≤  U v)
    (q : ℕ) (hq : 0 < q) {B : ℝ} (hB : 0  ≤  B)
    (hmean : (∫v,U v ∂gaussianSample d m)  ≤  B^2)
    (hfourth : (∫v,(U v-∫w,U w ∂gaussianSample d m)^4 ∂gaussianSample d m)  ≤ 
      (d : ℝ)^(-2 : ℤ)*B^8) :
    gaussianSample d m {v | 9*((q : ℝ)*B)^2 < U v}  ≤ 
      ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/(4096*(q : ℝ)^8)) := by
  have hint:=hpoly.integrable
  by_cases hBzero : B=0
  · subst B
    have hi : (∫v,U v ∂gaussianSample d m)=0 :=
      le_antisymm (by simpa using hmean) (integral_nonneg hU)
    have hae:=(integral_eq_zero_iff_of_nonneg hU hint).mp hi
    have hz : gaussianSample d m {v | 9*((q : ℝ)*0)^2 < U v}=0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with v hv
      change U v=0 at hv
      simp [hv]
    rw [hz]
    exact bot_le
  have hBpos : 0 < B:=lt_of_le_of_ne hB (Ne.symm hBzero)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqone : (1 : ℝ)  ≤  q := by exact_mod_cast (by omega : 1  ≤  q)
  have hBscale : B  ≤  (q : ℝ)*B := by nlinarith
  have hBs : B^2  ≤  ((q : ℝ)*B)^2:=pow_le_pow_left₀ hB hBscale 2
  have hden : 0 < (8*((q : ℝ)*B)^2)^4 := by positivity
  have hcenter : IsPolyFn (fun v : Fin m → Fin d → ℝ=>U v-∫w,U w ∂gaussianSample d m) := by
    simpa only [sub_eq_add_neg] using hpoly.add
      (IsPolyFn.const (-(∫w,U w ∂gaussianSample d m)))
  have hi:=(hcenter.pow 4).integrable
  have hsub (v : Fin m → Fin d → ℝ) (hv : 9*((q : ℝ)*B)^2 < U v) :
      1  ≤  (U v-∫w,U w ∂gaussianSample d m)^4/(8*((q : ℝ)*B)^2)^4 := by
    have hb : 8*((q : ℝ)*B)^2  ≤  U v-∫w,U w ∂gaussianSample d m := by
      linarith only [hmean,hv,hBs]
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀
      (by positivity : (0 : ℝ)  ≤  8*((q : ℝ)*B)^2) hb 4
  have halg (a : ℝ) : a*B^8/(8*((q : ℝ)*B)^2)^4=a/(4096*(q : ℝ)^8) := by
    field_simp [hBzero,hqR.ne']
    ring
  calc
    _  ≤  ENNReal.ofReal (∫v,(U v-∫w,U w ∂gaussianSample d m)^4/(8*((q : ℝ)*B)^2)^4
        ∂gaussianSample d m) :=
      (hi.div_const _).measure_le_integral
        (Eventually.of_forall (fun v=>div_nonneg (by positivity) hden.le)) hsub
    _  ≤  ENNReal.ofReal (((d : ℝ)^(-2 : ℤ)*B^8)/(8*((q : ℝ)*B)^2)^4) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right hfourth hden.le
    _=_:=congrArg ENNReal.ofReal (halg _)

/-- The ACTUAL finite prefix count is paid by the prescribed order.
The original source budget is used only in the genuine long-cap bound. -/
theorem eventually_true_prefix_card_le_order_pow_eight (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      ((mpLongInverseCap κ d N+1 : ℕ) : ℝ)  ≤  (sharpenedTraceOrder ε d : ℝ)^8 := by
  have hl : ∀ᶠ d : ℕ in atTop,κ+3  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (κ+3)
  filter_upwards [eventually_sharpenedTraceOrder ε,hl,eventually_ge_atTop (1 : ℕ)]
    with d ho hl hd N Dv hbudget
  have hL : 1  ≤  Real.log (d : ℝ) := by linarith
  have hL0 : 0  ≤  Real.log (d : ℝ) := by linarith
  have hm:=mul_le_mul_of_nonneg_left ho.2.2.2.1 (Nat.cast_nonneg (sharpenedTraceOrder ε d))
  have hq : Real.log (d : ℝ)  ≤  (sharpenedTraceOrder ε d : ℝ) := by
    nlinarith only [ho.2.2.2.2,hm,hL0]
  have hcap:=mpLongInverseCap_le_log_multiple_of_budget hκ hL hbudget
  have hc : ((mpLongInverseCap κ d N+1 : ℕ) : ℝ)  ≤  (κ+3)*Real.log (d : ℝ) := by
    push_cast
    nlinarith only [hcap,hL]
  calc
    _  ≤  (κ+3)*Real.log (d : ℝ):=hc
    _  ≤  Real.log (d : ℝ)^2 := by
      have hh:=mul_le_mul_of_nonneg_right hl hL0
      nlinarith only [hh]
    _  ≤  Real.log (d : ℝ)^8:=pow_le_pow_right₀ hL (by decide : 2  ≤  8)
    _  ≤  _:=pow_le_pow_left₀ hL0 hq 8

/-- Stronger per-cap tail from the SAME original-H mean and centered
fourth moment, including B=0. Analytic room is proved at the true cap. -/
theorem eventually_combination_inverseEnergy_order_scaled_failure_le
    (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      M  ≤  mpLongInverseCap κ d N →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | 9*((sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv)^2 <
        combinationEnergy H (mpInversePolynomial γ M) v}  ≤ 
          ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/(4096*(sharpenedTraceOrder ε d : ℝ)^8)) := by
  filter_upwards [FourthScalar.eventually_fourth_energy_ratio_small κ hκ,
    MeanScalar.eventually_mean_energy_ratio_small κ hκ,eventually_sharpenedTraceOrder ε,
    eventually_ge_atTop (2000 : ℕ)]
    with d hfourthRoom hmeanRoom ho hd H N Dv M A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
  have hproper : ∀τ∈H.support,ProperHorizontalShape τ:=horizontalSpace_support hH
  have hA : 0  ≤  A:=(finiteCoefficientL1_nonneg H).trans hL1
  have hroom4 : ∀ S : ℕ,S  ≤  8*Dv → FourthScalar.ratio S (2*(S+8*M+8)) d  ≤  1/2 := by
    intro S hS
    exact (FourthScalar.ratio_mono_excess S _ _ d (by omega)).trans
      (hfourthRoom N Dv S hbudget hS)
  have hroom1 : ∀ S : ℕ,S  ≤  2*Dv → MeanScalar.ratio S (2*(S+2*M+2)) d  ≤  1/2 := by
    intro S hS
    exact hmeanRoom N Dv S M hbudget hS hM
  have hmean:=integral_combination_inverseEnergy_mean_le
    H Dv d m M A γ hproper hsize hL1 hd hm hcal hγ0 hγ1 hroom1
  have hfourth:=integral_combination_inverseEnergy_centered_fourth_le
    H Dv d m M A γ hproper hsize hL1 hd hm hcal hγ0 hγ1 hroom4
  exact energy_order_scaled_failure_le (combinationEnergy H (mpInversePolynomial γ M))
    (combinationEnergy_isPolyFn H _ (by omega)) (combinationEnergy_nonneg H _)
    (sharpenedTraceOrder ε d) ho.2.1 (originalSourceEnergyRadius_nonneg hA Dv) hmean hfourth

/-- An actual finite union over ALL M<=T, not a per-M eventual assertion.
Its qB radius uses the one trace-order reserve available in scalar feedback. -/
theorem eventually_combination_inverseEnergy_all_prefix_failure_le
    (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ∃ M  ≤  mpLongInverseCap κ d N,
        9*((sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv)^2 <
          combinationEnergy H (mpInversePolynomial γ M) v}  ≤ 
            ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) := by
  filter_upwards [eventually_combination_inverseEnergy_order_scaled_failure_le ε κ hκ,
    eventually_true_prefix_card_le_order_pow_eight ε κ hκ,eventually_sharpenedTraceOrder ε]
    with d hevent hcard ho H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1
  let q:=sharpenedTraceOrder ε d
  let T:=mpLongInverseCap κ d N
  let c:=(d : ℝ)^(-2 : ℤ)/(4096*(q : ℝ)^8)
  let E : Fin (T+1) → Set (Fin m → Fin d → ℝ) := fun M=>
    {v | 9*((q : ℝ)*originalSourceEnergyRadius A Dv)^2 <
      combinationEnergy H (mpInversePolynomial γ M.val) v}
  have hqR : (0 : ℝ) < q := by
    dsimp only [q]
    exact_mod_cast ho.2.1
  have hc : 0  ≤  c := by dsimp only [c];positivity
  have hs : {v : Fin m → Fin d → ℝ | ∃ M  ≤  T,
      9*((q : ℝ)*originalSourceEnergyRadius A Dv)^2 < combinationEnergy H (mpInversePolynomial γ M) v}=
      ⋃ M : Fin (T+1),E M := by
    ext v
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,E]
    constructor
    · rintro ⟨M,hM,hv⟩
      exact ⟨⟨M,Nat.lt_succ_iff.mpr hM⟩,hv⟩
    · rintro ⟨M,hv⟩
      exact ⟨M.val,Nat.le_of_lt_succ M.isLt,hv⟩
  rw [hs]
  calc
    _  ≤  ∑M : Fin (T+1),gaussianSample d m (E M):=measure_iUnion_fintype_le _ E
    _  ≤  ∑_M : Fin (T+1),ENNReal.ofReal c := by
      apply Finset.sum_le_sum
      intro M hM
      exact hevent H N Dv M.val A hH hsize hL1 hbudget
        (Nat.le_of_lt_succ M.isLt) m γ hm hcal hγ0 hγ1
    _=ENNReal.ofReal (∑_M : Fin (T+1),c) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _=>hc)).symm
    _=ENNReal.ofReal (((T+1 : ℕ) : ℝ)*c) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _  ≤  _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _  ≤  (q : ℝ)^8*c:=mul_le_mul_of_nonneg_right (hcard N Dv hbudget) hc
        _=_ := by dsimp only [c];field_simp [hqR.ne']

/-- The simultaneous source norm statement includes zero source budgets
and follows from the actual joint ENERGY event. -/
theorem eventually_combination_inverseEnergy_all_prefix_sqrt_failure_le
    (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ (H : FramedCombination) (N Dv : ℕ) (A : ℝ),
      H∈horizontalSpace → (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv) →
      finiteCoefficientL1 H  ≤  A → ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ) →
      ∀ (m : ℕ) (γ : ℝ),0 < m → 2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4  ≤  γ → γ  ≤  3/4 →
      gaussianSample d m {v | ∃ M  ≤  mpLongInverseCap κ d N,
        ¬Real.sqrt (combinationEnergy H (mpInversePolynomial γ M) v)  ≤ 
          3*(sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv}  ≤ 
            ENNReal.ofReal ((d : ℝ)^(-2 : ℤ)/4096) := by
  filter_upwards [eventually_combination_inverseEnergy_all_prefix_failure_le ε κ hκ]
    with d hbound H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1
  have hA : 0  ≤  A:=(finiteCoefficientL1_nonneg H).trans hL1
  have hB:=originalSourceEnergyRadius_nonneg hA Dv
  apply (measure_mono (show {v : Fin m → Fin d → ℝ | ∃ M  ≤  mpLongInverseCap κ d N,
      ¬Real.sqrt (combinationEnergy H (mpInversePolynomial γ M) v)  ≤ 
        3*(sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv} ⊆
      {v | ∃ M  ≤  mpLongInverseCap κ d N,
        9*((sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv)^2 <
          combinationEnergy H (mpInversePolynomial γ M) v} from ?_)).trans
    (hbound H N Dv A hH hsize hL1 hbudget m γ hm hcal hγ0 hγ1)
  rintro v ⟨M,hM,hv⟩
  refine ⟨M,hM,lt_of_not_ge (fun he=>hv ?_)⟩
  apply (Real.sqrt_le_left (by positivity :
    0  ≤  3*(sharpenedTraceOrder ε d : ℝ)*originalSourceEnergyRadius A Dv)).mpr
  nlinarith only [he]

end EllipsoidFitting.Graph.CompressedLiftGram.SourceEnergy.Probability

end
