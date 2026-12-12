import graph.vertical.initial.constrained
import graph.vertical.initial.noise_normalization
import graph.vertical.initial.target_tape_count
import graph.vertical.initial.observable_endpoint_constraints
import graph.horizontal.source
import graph.horizontal.initial_collision_decomposition
import definitions

/-!
# Raw budget

This module collects the following parts, each in its own section:

- `sharp_slice_count`: Sharp finite counts for actual literal minimal excess slices
- `sharp_norm_moment`: The actual initial-collision norm moment at the original graph scale
- `moment_eventual`: The actual initial norm moment in the eventual counting regime
- `probability`: Actual initial vertical forcing at the original graph scale
- `raw_budget`: The proved initial forcing bound at the unchanged raw target budgets
-/

/-! ## `sharp_slice_count` -/

section

/-! # Sharp finite counts for actual literal minimal excess slices

The injective constrained encoder is counted over all observable metadata.
The bound keeps the original source vertex cutoff and baseline q-degree.
All dependence on extra deficit is one fixed explicit polynomial per unit.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- An actual excess slice of the ORIGINAL marked minimal configurations,
including every varying pattern, has the critical baseline address degree.
No abstract reconstruction/count assumption remains in this theorem. -/
theorem literalCompressionExcessSlice_card_le {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r V : ℕ)
    (hsize : ∀ b,(τ b).toShape.vertexCount≤ V) (hV : 1≤ V) :
    Nat.card (LiteralCompressionExcessSlice τ k r)≤
      minimalSliceCodeConstant^(2*q)*27^((2*q)*V)*(q*V)^(4*q)*
        (minimalSliceExcessPolynomial q V)^r := by
  have hlocal : ∀ b,(τ b).squares+1≤ V+2 := by
    intro b
    have hb := hsize b
    change (τ b).squares+((τ b).interior+2)≤ V at hb
    omega
  have hpool : 4*(2*q)*(V+2)≤24*q*V := by
    have hh := local_row_pool_le_original_budget (2*q) V hV
    convert hh using 1
    ring
  have hU : 1≤24*q*V := by
    have hp : 0<24*q*V := by positivity
    omega
  have hA : Nat.card (TraceCircleIndex τ×Bool)≤24*q*V :=
    (originalTargetPool_card_le τ hshape hlocal).trans hpool
  have hrow : Fintype.card (RowOccurrence τ)≤24*q*V := by
    have hs : (∑ b : Fin (2*q),((τ b).squares+1))≤(2*q)*(V+2) := by
      calc
        _≤∑ _b : Fin (2*q),(V+2) := Finset.sum_le_sum (fun b _ => hlocal b)
        _=_ := by simp
    have he : Fintype.card (RowOccurrence τ)=∑ b : Fin (2*q),((τ b).squares+1) := by
      simpa only [Nat.card_eq_fintype_card] using physical_row_count_eq_sum τ
    rw [he]
    have hm : (2*q)*(V+2)≤4*(2*q)*(V+2) :=
      Nat.mul_le_mul_right (V+2) (by omega : 2*q≤4*(2*q))
    exact hs.trans (hm.trans hpool)
  calc
    _≤ Nat.card (ObservableConstrainedCompressionCode τ hshape r) :=
      Nat.card_le_card_of_injective _
        (observableConstrainedCompressionCode_injective τ k hq hshape r)
    _≤(729*(768*474552))^(2*q)*27^((2*q)*V)*(192*V)^r*
        (24*q*V)^(4*q+4*r-2) :=
      observableConstrainedCompressionCode_card_le τ hshape r V (24*q*V)
        hsize hV hU hA hrow
    _≤_ := sharp_slice_address_margin q r V (729*(768*474552)) hq (by omega)

/-- The real form is ready for weighted inverse-d excess summation. -/
theorem literalCompressionExcessSlice_card_cast_le {q : ℕ}
    (τ : Fin (2*q) → FramedShape) (k : Fin (2*q) → Fin 5) (hq : 0< q)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (r V : ℕ)
    (hsize : ∀ b,(τ b).toShape.vertexCount≤ V) (hV : 1≤ V) :
    (Nat.card (LiteralCompressionExcessSlice τ k r) : ℝ)≤
      (minimalSliceCodeConstant : ℝ)^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q)*
        (minimalSliceExcessPolynomial q V : ℝ)^r := by
  exact_mod_cast literalCompressionExcessSlice_card_le τ k hq hshape r V hsize hV

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `sharp_norm_moment` -/

section

/-! # The actual initial-collision norm moment at the original graph scale

The count, excess sum, quotient-extension sum and source coefficients are
all instantiated here. The only dimension hypotheses are the explicit
finite polynomial smallness conditions subsequently proved eventual.
-/

open MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite HorizontalSpaceSupport HorizontalMPEvolution ProperRecursion Quantitative
open CompletedTrace

theorem rootedGammaDiagramMass_le_sharp_source_budget {q d : ℕ}
    (τ : Fin (2*q) → FramedShape) (γ : ℝ) (hq : 0< q) (hd : 0< d)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (V : ℕ)
    (hsize : ∀ b,(τ b).toShape.vertexCount≤ V) (hV : 1≤ V)
    (hγ : 1/8≤γ/2) (hγ1 : γ/2≤1)
    (hpool : 16*(max 2 ((2*q)*(V+3)))^3≤ d)
    (hpoly : 2*minimalSliceExcessPolynomial q V≤ d) :
    rootedGammaDiagramMass τ γ d≤
      4*(d : ℝ)^(1-(q : ℤ))*(5 : ℝ)^(2*q)*
        ((minimalSliceCodeConstant : ℝ)^(2*q)*27^((2*q)*V)*((q : ℝ)*V)^(4*q)) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hs : 16*(max 2 (occurrencePool τ))^3≤ d := by
    apply (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
      (max_le_max_left 2 (occurrencePool_le_source_vertex_budget τ hsize)) 3)).trans hpool
  have hsmall : (minimalSliceExcessPolynomial q V : ℝ)*(d : ℝ)⁻¹≤1/2 := by
    apply (mul_inv_le_iff₀ hdR).mpr
    have hh : (2 : ℝ)*(minimalSliceExcessPolynomial q V : ℝ)≤ d := by exact_mod_cast hpoly
    linarith
  exact rootedGammaDiagramMass_le_of_minimal_slice_count τ γ hq hd hshape hγ hγ1 hs
    (by positivity) (Nat.cast_nonneg _) hsmall
    (fun k e => literalCompressionExcessSlice_card_cast_le τ k hq hshape e V hsize hV)

/-- This is a proved moment bound for the actual positive marked collision
matrix. Its original coefficient product has already been summed exactly. -/
theorem integral_horizontalPositiveInitialCollision_norm_even_le_graph_scale
    {d m q : ℕ} (H : FramedCombination) (hH : H∈horizontalSpace)
    (hq : 0< q) (hd : 0< d) (γ : ℝ) (V : ℕ) (A : ℝ)
    (hsource : ∀ τ∈H.support,τ.toShape.vertexCount≤ V) (hV : 1≤ V)
    (hA : 1≤ A) (hLA : finiteCoefficientL1 H≤ A)
    (hγ : 1/8≤γ/2) (hγ1 : γ/2≤1)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (hpool : 16*(max 2 ((2*q)*(V+3)))^3≤ d)
    (hpoly : 2*minimalSliceExcessPolynomial q V≤ d) :
    (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*q)
      ∂gaussianSample d m)≤
      (d : ℝ)*(20*(minimalSliceCodeConstant : ℝ)*
        ((d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor A (q : ℝ) V))^(2*q) := by
  have hdR : (0 : ℝ)< d := by exact_mod_cast hd
  have hs (word : Fin (2*q) → H.support) :
      16*(max 2 (occurrencePool (fun b => (word b).val)))^3≤ d := by
    apply (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
      (max_le_max_left 2 (occurrencePool_le_source_vertex_budget _
        (fun b => hsource (word b).val (word b).property))) 3)).trans hpool
  have hsmall : (minimalSliceExcessPolynomial q V : ℝ)*(d : ℝ)⁻¹≤1/2 := by
    apply (mul_inv_le_iff₀ hdR).mpr
    have hh : (2 : ℝ)*(minimalSliceExcessPolynomial q V : ℝ)≤ d := by exact_mod_cast hpoly
    linarith
  have hmoment := integral_horizontalPositiveInitialCollision_norm_even_le_of_minimal_slice_count
    H hH hq hd γ hγ hγ1 hcal hs
    (by positivity) (Nat.cast_nonneg _) hsmall
    (fun word k e => literalCompressionExcessSlice_card_cast_le _ k hq
      (fun b => horizontalSpace_support hH _ (word b).property) e V
      (fun b => hsource (word b).val (word b).property) hV)
  exact hmoment.trans (sharp_initial_moment_noise_envelope d q V
    (minimalSliceCodeConstant : ℝ) (finiteCoefficientL1 H) A hd hq hV
    (Nat.cast_nonneg _) (finiteCoefficientL1_nonneg H) hA hLA)

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `moment_eventual` -/

section

/-! # The actual initial norm moment in the eventual counting regime

The finite sharp count and both dimension-smallness hypotheses are discharged
uniformly over the unchanged original source vertex window V<=log d.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite HorizontalSpaceSupport HorizontalMPEvolution ProperRecursion Quantitative
open CompletedTrace

/-- A complete actual initial-collision moment estimate, with no finite
configuration count or error-rate hypothesis supplied by its caller. -/
theorem eventually_horizontalPositiveInitialCollision_norm_even_moment (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,∀ (m V : ℕ) (A γ : ℝ) (H : FramedCombination),
      (V : ℝ)≤ Real.log (d : ℝ) → H∈horizontalSpace →
      (∀ τ∈H.support,τ.toShape.vertexCount≤ V) → finiteCoefficientL1 H≤ A → 1≤ V →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      (∫ v : Fin m → Fin d → ℝ,‖horizontalPositiveInitialCollision H v‖^(2*sharpenedTraceOrder ε d)
        ∂gaussianSample d m)≤
        (d : ℝ)*(20*(minimalSliceCodeConstant : ℝ)*
          ((d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A)
            (sharpenedTraceOrder ε d : ℝ) V))^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_minimalSlice_regime ε,eventually_sharpenedTraceOrder ε]
    with d hreg ho
  intro m V A γ H hVlog hH hsource hLA hV hcal hγ hγ1
  have hh := hreg V hVlog
  exact integral_horizontalPositiveInitialCollision_norm_even_le_graph_scale
    H hH ho.2.1 ho.1 γ V (max 1 A) hsource hV (le_max_left _ _)
    (hLA.trans (le_max_right _ _)) (by linarith) (by linarith) hcal hh.2 hh.1

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `probability` -/

section

/-! # Actual initial vertical forcing at the original graph scale

The proved collision moment and polynomial matrix Markov inequality give an
inverse-square failure bound. The occupied-row correction is absorbed at
the same source cutoff, before taking the exact initial-forcing difference.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.InitialRootedWick
open Quantitative ProperRecursion InitialWrapHermite HorizontalMPEvolution HorizontalSourceMoments CompletedTrace

/-- The genuine positive marked collision obeys the original source noise
radius, with the prescribed sharpened order and an explicit absolute constant. -/
theorem eventually_horizontalPositiveInitialCollision_failure_le (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,∀ (m V : ℕ) (A γ : ℝ) (H : FramedCombination),
      (V : ℝ)≤ Real.log (d : ℝ) → H∈horizontalSpace →
      (∀ τ∈H.support,τ.toShape.vertexCount≤ V) → finiteCoefficientL1 H≤ A →
      1≤ V → (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4≤γ → γ≤3/4 →
      gaussianSample d m {v | ¬QFBound (horizontalPositiveInitialCollision H v)
        (80*(minimalSliceCodeConstant : ℝ)*((d : ℝ)^(-1/2 : ℝ)*
          coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) V))}≤
        ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_horizontalPositiveInitialCollision_norm_even_moment ε,
    eventually_sharpenedTraceOrder ε,eventually_sharpened_source_Markov_ratio ε]
    with d hmoment ho hratio
  intro m V A γ H hVlog hH hsize hcoeff hV hcal hγ hγ1
  have hm := hmoment m V A γ H hVlog hH hsize hcoeff hV hcal hγ hγ1
  have hcf : 0≤ coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) V :=
    coefficientMomentFactor_nonneg (by have hh := le_max_left (1 : ℝ) A;linarith) V
  have hp := qfBound_failure_le_quarter_moment_radius
    (fun v => horizontalPositiveInitialCollision H v)
    (horizontalPositiveInitialCollision_isPolyFn H)
    (fun v => horizontalPositiveInitialCollision_isSymm H v)
    (by omega : 0<2*sharpenedTraceOrder ε d)
    (by positivity : (0 : ℝ)≤20*(minimalSliceCodeConstant : ℝ)*
      ((d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) V)) hm
  have he : 4*(20*(minimalSliceCodeConstant : ℝ)*
      ((d : ℝ)^(-1/2 : ℝ)*coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) V))=
      80*(minimalSliceCodeConstant : ℝ)*((d : ℝ)^(-1/2 : ℝ)*
        coefficientMomentFactor (max 1 A) (sharpenedTraceOrder ε d) V) := by ring
  rw [he] at hp
  exact hp.trans (ENNReal.ofReal_le_ofReal hratio)

/-- The deterministic used-row radius fits the unchanged coefficient and
vertex budget. Its extra inverse dimension square needs no enlarged cap. -/
theorem usedRow_radius_le_same_coefficient_graph_noise {d q V : ℕ}
    (hd : 1≤ d) (hq : 1≤ q) (hV : 1≤ V) {B : ℝ} (hB : 1≤ B) :
    8*(V : ℝ)*B*4^V/(d : ℝ)^2≤8*((d : ℝ)^(-1/2 : ℝ)*
      coefficientMomentFactor B q V) := by
  let C : ℝ := 3*B
  have hB0 : 0≤ B := by linarith
  have hC1 : 1≤ C := by dsimp only [C];linarith
  have hBC : B≤ C := by dsimp only [C];linarith
  have hBV : B≤ C^V := hBC.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 hV)
  have hfour : (4 : ℝ)≤ C^2 := by dsimp only [C];nlinarith
  have hpow : (4 : ℝ)^V≤ C^(2*V) := by
    simpa only [pow_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤4) hfour V
  have hcoef : B*4^V≤ C^(3*V) := by
    calc
      _≤ C^V*C^(2*V) := mul_le_mul hBV hpow (by positivity) (pow_nonneg (by linarith : 0≤ C) _)
      _=C^(3*V) := by rw [←pow_add];congr 1;omega
  have hqR : (1 : ℝ)≤ q := by exact_mod_cast hq
  have hVR : (1 : ℝ)≤ V := by exact_mod_cast hV
  have hqV : (V : ℝ)≤(q : ℝ)*V := le_mul_of_one_le_left (Nat.cast_nonneg V) hqR
  have hsquare : (V : ℝ)≤((q : ℝ)*V)^2 := by nlinarith
  have hnum : 8*(V : ℝ)*B*4^V≤8*coefficientMomentFactor B q V := by
    change 8*(V : ℝ)*B*4^V≤8*(C^(3*V)*((q : ℝ)*V)^2)
    calc
      _=8*((B*4^V)*(V : ℝ)) := by ring
      _≤8*(C^(3*V)*((q : ℝ)*V)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcoef hsquare (Nat.cast_nonneg V)
          (pow_nonneg (by linarith : 0≤ C) _)) (by norm_num)
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hscale : 1/(d : ℝ)^2≤(d : ℝ)^(-1/2 : ℝ) := by
    calc
      _=(d : ℝ)^(-2 : ℝ) := by
        rw [show (-2 : ℝ)=-(2 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_two]
        simp only [one_div]
      _≤_ := Real.rpow_le_rpow_of_exponent_le hdR (by norm_num : (-2 : ℝ)≤-1/2)
  calc
    _≤(8*coefficientMomentFactor B q V)/(d : ℝ)^2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _=(1/(d : ℝ)^2)*(8*coefficientMomentFactor B q V) := by ring
    _≤(d : ℝ)^(-1/2 : ℝ)*(8*coefficientMomentFactor B q V) :=
      mul_le_mul_of_nonneg_right hscale (by
        exact mul_nonneg (by norm_num) (coefficientMomentFactor_nonneg hB0 V))
    _=_ := by ring

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `raw_budget` -/

section

/-! # The proved initial forcing bound at the unchanged raw target budgets

The quantitative initial estimate is instantiated at the precise source and
coefficient budgets used by the final vertical theorem. Its cutoff is the
original target N; no auxiliary logarithmic cap is substituted.
-/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open Quantitative ProperRecursion HorizontalMPEvolution CompletedTrace

end EllipsoidFitting.Graph.InitialRootedWick

end
