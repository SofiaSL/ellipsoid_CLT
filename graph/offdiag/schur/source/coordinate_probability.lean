import graph.offdiag.schur.source.ordinary_source_budget
import graph.multi.walk.marked_gap_long_cap_base_room
import graph.offdiag.schur.source.coordinate

/-!
# Coordinate probability

This module collects the following parts, each in its own section:

- `ordinary_dimension_room`
- `coordinate_probability`
-/

/-! ## `ordinary_dimension_room` -/

section

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar
open InitialWrapHermite MPInverse EllipsoidFitting.Quantitative

noncomputable def rowLogConstant (C0 : ℝ) : ℝ := 1735+848*C0
noncomputable def addressLogConstant (C0 : ℝ) : ℝ :=
  (4 : ℝ)^1544*(rowLogConstant C0)^1930
noncomputable def ratioLogConstant (C0 : ℝ) : ℝ :=
  (17 : ℝ)^53*Real.exp 24*addressLogConstant C0*(8 : ℝ)^11*2

set_option exponentiation.threshold 3088 in
/-- The source count may grow with the actual trace order. Only the
surplus-address maximum sees M, and its logarithmic degree stays fixed. -/
theorem addressBase_at_degree_cap_le_log_power {L C0 : ℝ}
    (hL : 1  ≤  L) (_hC0 : 0  ≤  C0) {S j M Dv : ℕ}
    (hM : (M : ℝ)  ≤  C0*L) (hDv : (Dv : ℝ)  ≤  L)
    (hj : (j : ℝ)  ≤  2*L^3) (hS : S  ≤  j*Dv) :
    addressBase S j (2*(S+j*M+j))  ≤  addressLogConstant C0*L^7720 := by
  have hL0 : 0  ≤  L := by linarith
  have h34 : L^3  ≤  L^4 := pow_le_pow_right₀ hL (by decide : 3  ≤  4)
  have h14 : 1  ≤  L^4 := one_le_pow₀ hL
  have hj4 : (j : ℝ)  ≤  2*L^4 := hj.trans (mul_le_mul_of_nonneg_left h34 (by norm_num))
  have hSj : (S : ℝ)  ≤  (j : ℝ)*(Dv : ℝ) := by exact_mod_cast hS
  have hsprod := mul_le_mul hj hDv (Nat.cast_nonneg Dv) (by positivity : (0 : ℝ)  ≤  2*L^3)
  have hSlog : (S : ℝ)  ≤  2*L^4 := hSj.trans (hsprod.trans_eq (by ring))
  have hmprod := mul_le_mul hj hM (Nat.cast_nonneg M) (by positivity : (0 : ℝ)  ≤  2*L^3)
  have hjM : (j : ℝ)*(M : ℝ)  ≤  2*C0*L^4 := hmprod.trans_eq (by ring)
  have hrow : ((rowPool S j (2*(S+j*M+j))+1 : ℕ) : ℝ)  ≤  rowLogConstant C0*L^4 := by
    unfold rowPool rowLogConstant
    push_cast
    nlinarith only [hSlog,hj4,hjM,h14]
  have hrow4 : ((4*rowPool S j (2*(S+j*M+j))+1 : ℕ) : ℝ)  ≤  4*rowLogConstant C0*L^4 := by
    push_cast at hrow ⊢
    linarith
  unfold addressBase addressLogConstant
  calc
    _  ≤  (rowLogConstant C0*L^4)^386*(4*rowLogConstant C0*L^4)^1544 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hrow _)
        (pow_le_pow_left₀ (by positivity) hrow4 _) (by positivity) (by positivity)
    _ = _ := by ring

theorem ratio_mono_excess (S j E F d : ℕ) (hEF : E  ≤  F) :
    ratio S j E d  ≤  ratio S j F d := by
  have hr : rowPool S j E  ≤  rowPool S j F := by unfold rowPool;omega
  have h1 : ((rowPool S j E+1 : ℕ) : ℝ)  ≤  ((rowPool S j F+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : rowPool S j E+1  ≤  rowPool S j F+1)
  have h4 : ((4*rowPool S j E+1 : ℕ) : ℝ)  ≤  ((4*rowPool S j F+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4*rowPool S j E+1  ≤  4*rowPool S j F+1)
  have ha : addressBase S j E  ≤  addressBase S j F := by
    unfold addressBase
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
      (pow_le_pow_left₀ (by positivity) h4 _) (by positivity) (by positivity)
  unfold ratio
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)) (by positivity)

/-- Existing q=o(log^3 d) is sufficient. The true growing source count
and degree cap produce log^7720(d)/d, with no exponential in q in the ratio. -/
theorem eventually_ordinary_ratio_small (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv j S M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      j  ≤  2*sharpenedTraceOrder ε d  →  S  ≤  j*Dv  →  M  ≤  mpLongInverseCap κ d N  → 
      ratio S j (2*(S+j*M+j)) d  ≤  1/2 := by
  let C0 : ℝ := κ+2
  let c : ℝ := ratioLogConstant C0
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=7720)).const_mul_left (2*c)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop,1  ≤  Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hq := (sharpenedTraceOrder_isLittleO_log_cube ε).def zero_lt_one
  filter_upwards [hs,hl,hq,eventually_ge_atTop (1 : ℕ)]
    with d hs hl hq hd N Dv j S M hbudget hj hS hM
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd0 : (0 : ℝ)  ≤  d := hdpos.le
  have hL0 : 0  ≤  Real.log (d : ℝ) := by linarith
  have hdim : 2*c*Real.log (d : ℝ)^7720  ≤  (d : ℝ) :=
    by
      rw [Function.comp_apply, Function.comp_apply, id_eq, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hd0] at hs
      exact (le_abs_self _).trans hs
  have hqb : (sharpenedTraceOrder ε d : ℝ)  ≤  Real.log (d : ℝ)^3 := by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hL0 3),one_mul] using hq
  have hjR : (j : ℝ)  ≤  2*Real.log (d : ℝ)^3 := by
    have hh : (j : ℝ)  ≤  2*(sharpenedTraceOrder ε d : ℝ) := by exact_mod_cast hj
    linarith only [hh,hqb]
  have hDvR : (Dv : ℝ)  ≤  Real.log (d : ℝ) := by
    push_cast at hbudget
    linarith only [hbudget, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hMR : (M : ℝ)  ≤  C0*Real.log (d : ℝ) :=
    (show (M : ℝ)  ≤  (mpLongInverseCap κ d N : ℝ) by exact_mod_cast hM).trans hcap
  have ha := addressBase_at_degree_cap_le_log_power (C0:=C0) hl
    (by dsimp only [C0];linarith) hMR hDvR hjR hS
  let k : ℝ := (17 : ℝ)^53*Real.exp 24*addressBase S j (2*(S+j*M+j))*(8 : ℝ)^11*2
  have hk : k  ≤  c*Real.log (d : ℝ)^7720 := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (by positivity : 0  ≤  (17 : ℝ)^53*Real.exp 24))
          (by positivity : 0  ≤  (8 : ℝ)^11)) (by norm_num : (0 : ℝ)  ≤  2)
    dsimp only [k,c,ratioLogConstant] at *
    nlinarith only [hh]
  have hr : ratio S j (2*(S+j*M+j)) d  ≤  c*Real.log (d : ℝ)^7720/(d : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hd0)
    dsimp only [ratio,k] at *
    convert hh using 1 <;> (try rw [div_eq_mul_inv]) <;> ring
  have hp : c*Real.log (d : ℝ)^7720/(d : ℝ)  ≤  (1 : ℝ)/2 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith only [hdim]
  exact hr.trans hp

/-- The literal j=2q ordinary common-coordinate specialization, uniform
at every shorter true long cap and every original source square budget. -/
theorem eventually_ordinary_coordinate_ratio_small (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv S M : ℕ,
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      S  ≤  2*sharpenedTraceOrder ε d*Dv  →  M  ≤  mpLongInverseCap κ d N  → 
      ratio S (2*sharpenedTraceOrder ε d)
        (2*(S+2*sharpenedTraceOrder ε d*M+2*sharpenedTraceOrder ε d)) d  ≤  1/2 := by
  filter_upwards [eventually_ordinary_ratio_small ε κ hκ] with d hd N Dv S M hbudget hS hM
  exact hd N Dv (2*sharpenedTraceOrder ε d) S M hbudget (Nat.le_refl _) hS hM

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Scalar

end

/-! ## `coordinate_probability` -/

section

open Filter MeasureTheory Matrix Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Probability
open Combination ProperRecursion HorizontalSpaceSupport MPInverse Quantitative

/-- The actual diagonal source response has the prescribed quadratic trace
order scale, uniformly for every shorter genuine long inverse cap. The
moment is proved for the original H, and zero coefficient budgets are included. -/
theorem eventually_coordinateDiagonal_failure_le (ε κ : ℝ) (hκ : 0  ≤  κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv M : ℕ) (A : ℝ),
      H ∈ horizontalSpace  →  (∀τ∈H.support,τ.toShape.vertexCount  ≤  Dv)  → 
      finiteCoefficientL1 H  ≤  A  → 
      ((Dv+3*N+7 : ℕ) : ℝ)  ≤  Real.log (d : ℝ)  → 
      M  ≤  mpLongInverseCap κ d N  → 
      ∀ (m : ℕ) (γ : ℝ), 0 < m  →  2*((m : ℝ)/(d : ℝ)^2)=γ  → 
      1/4  ≤  γ  →  γ  ≤  3/4  → 
      gaussianSample d m {v | ¬QFBound
        (coordinateDiagonal H (mpInversePolynomial γ M) v)
        (4*coordinateMomentRadius d (sharpenedTraceOrder ε d) Dv A)}  ≤ 
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [Scalar.eventually_ordinary_coordinate_ratio_small ε κ hκ,
    eventually_sharpenedTraceOrder ε,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_ge_atTop (2000 : ℕ)]
    with d hroom ho hratio hd H N Dv M A hH hsize hL1 hbudget hM m γ hm hcal hγ0 hγ1
  have hproper : ∀τ∈H.support,ProperHorizontalShape τ := horizontalSpace_support hH
  have hA : 0  ≤  A := (finiteCoefficientL1_nonneg H).trans hL1
  have hmoment := integral_coordinateDiagonal_norm_even_le H
    (sharpenedTraceOrder ε d) Dv d m M A γ ho.2.1
    hproper hsize hL1 hd hm hcal hγ0 hγ1
    (fun S hS=>hroom N Dv S M hbudget hS hM)
  have hp := HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m  →  Fin d  →  ℝ=>coordinateDiagonal H (mpInversePolynomial γ M) v)
    (coordinateDiagonal_isPolyFn H _ (by omega))
    (coordinateDiagonal_isSymm H _)
    (by omega : 0 < 2*sharpenedTraceOrder ε d)
    (coordinateMomentRadius_nonneg d _ Dv hA) hmoment
  exact hp.trans (ENNReal.ofReal_le_ofReal hratio)

end EllipsoidFitting.Graph.CompressedLiftGram.SourceCoordinate.Probability

end
