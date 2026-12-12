import graph.gaussian.row_labels
import proof.ridge.gaussian
import proof.bounded_product_integration
import graph.vertical.fresh.boundary_unrestricted_response
import graph.offdiag.lift
import graph.vertical.full.fresh
import graph.vertical.other.collision
import graph.vertical.row.creation_hilbert_moment
import graph.vertical.finite.forcing

/-!
# Long masked creation moment

This module collects the following parts, each in its own section:

- `fresh_quadratic_gate`
- `fresh_quadratic_max`
- `long_core`: Literal core interface for the vertical long-cap scaffold
- `long_creation_moment`
- `long_double_metadata`
- `long_masked_creation_moment`
-/

/-! ## `fresh_quadratic_gate` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator


namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
open GaussianRidgeMoments ProductVariance CompressedLiftGram
variable {d n : ℕ}

/-- The quadratic coefficient uses a source built only from the other rows. -/
noncomputable def freshQuadratic
    (K : (Fin n → Fin d → ℝ) → Mat d) (r : Fin (n+1))
    (v : Fin (n+1) → Fin d → ℝ) : ℝ :=
  v r ⬝ᵥ (K (deleteRow r v) *ᵥ v r)

@[simp] theorem deleteRow_insertNth (r : Fin (n+1)) (z : Fin d → ℝ)
    (v : Fin n → Fin d → ℝ) : deleteRow r (r.insertNth z v)=v := by
  ext j a
  simp [deleteRow]

@[simp] theorem freshQuadratic_insertNth
    (K : (Fin n → Fin d → ℝ) → Mat d) (r : Fin (n+1))
    (z : Fin d → ℝ) (v : Fin n → Fin d → ℝ) :
    freshQuadratic K r (r.insertNth z v)=z ⬝ᵥ (K v *ᵥ z) := by
  simp [freshQuadratic]

theorem measurable_deleteRow (r : Fin (n+1)) : Measurable (deleteRow (d:=d) r) := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_pi_apply _

theorem measurable_freshQuadratic
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K) (r : Fin (n+1)) :
    Measurable (freshQuadratic K r) := by
  unfold freshQuadratic
  have hdel := hK.comp (measurable_deleteRow (d:=d) r)
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.fun_mul (by fun_prop)
  apply Finset.measurable_sum
  intro j _
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hdel)).fun_mul (by fun_prop))

/-- The variance normalization and trace-zero condition give the full d^-64
gain for a fixed source matrix. -/
theorem gaussianPoint_quadratic128_le (hd : 0< d) (C : Mat d)
    (hC : C.IsSymm) (htr : C.trace=0) :
    (∫z : Fin d → ℝ, |z ⬝ᵥ (C *ᵥ z)|^128 ∂gaussianPoint d) ≤
      (2*(514 : ℝ)^128/(d : ℝ)^64)*‖C‖^128 := by
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have he : frobInner C C ≤ (Real.sqrt (d : ℝ)*‖C‖)^2 := by
    simpa only [mul_pow,Real.sq_sqrt hdR.le] using frobInner_self_le_dim_mul_opNorm_sq C
  have hh := integral_gaussianPoint_quadratic_even_le C hC
    (show 0≤ Real.sqrt (d : ℝ)*‖C‖ by positivity)
    (show |C.trace|≤ Real.sqrt (d : ℝ)*‖C‖ by rw [htr,abs_zero];positivity) he 64
  norm_num only [Nat.cast_ofNat,show 2*64=128 by decide,
    show 8*(64 : ℝ)+2=514 by norm_num] at hh
  apply hh.trans_eq
  have hs : (Real.sqrt (d : ℝ))^128=(d : ℝ)^64 := by
    rw [show 128=2*64 by decide,pow_mul,Real.sq_sqrt hdR.le]
  rw [div_pow,mul_pow,mul_pow,hs]
  have hp : (d : ℝ)^128=((d : ℝ)^64)^2 := by rw [←pow_mul]
  rw [hp]
  field_simp


-- This proof exceeds Lean's default recursion depth.
set_option maxRecDepth 10000 in
/-- Genuine product-law disintegration of a deleted-row quadratic coefficient.
There is no conditional-independence hypothesis. The sole source assumption
is its ordinary 128th operator-norm moment under the smaller sample law. -/
theorem freshQuadratic_failure_le (hd : 0< d)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace=0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n))
    (r : Fin (n+1)) {R : ℝ} (hR : 0< R) :
    gaussianSample d (n+1) {v | R < |freshQuadratic K r v|} ≤
      ENNReal.ofReal (((2*(514 : ℝ)^128/(d : ℝ)^64)/R^128)*
        ∫v, ‖K v‖^128 ∂gaussianSample d n) := by
  let B : Set (Fin (n+1) → Fin d → ℝ) := {v | R < |freshQuadratic K r v|}
  let f : (Fin (n+1) → Fin d → ℝ) → ℝ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B := measurableSet_lt measurable_const
    (measurable_freshQuadratic K hK r).abs
  have hf : Measurable f := measurable_const.indicator hB
  have hfbd (v) : |f v|≤1 := by by_cases hv : v∈B <;> simp [f,hv]
  have hfn (v) : 0≤ f v := by by_cases hv : v∈B <;> simp [f,hv]
  have hRP : 0< R^128 := pow_pos hR _
  have hinner (v : Fin n → Fin d → ℝ) :
      (∫z, f (r.insertNth z v) ∂gaussianPoint d) ≤
        ((2*(514 : ℝ)^128/(d : ℝ)^64)/R^128)*‖K v‖^128 := by
    have hi : Integrable (fun z : Fin d → ℝ=> |z ⬝ᵥ (K v *ᵥ z)|^128/R^128)
        (gaussianPoint d) := by
      have hh := (integrable_gaussianPoint_quadratic_pow (K v) 128).div_const (R^128)
      simpa only [show 128=2*64 by decide,pow_abs_two_mul] using hh
    have hpoint (z : Fin d → ℝ) : f (r.insertNth z v) ≤
        |z ⬝ᵥ (K v *ᵥ z)|^128/R^128 := by
      by_cases hb : r.insertNth z v∈B
      · have hq : R < |z ⬝ᵥ (K v *ᵥ z)| := by simpa only [B,Set.mem_ofPred_eq,
          freshQuadratic_insertNth] using hb
        simp only [f,Set.indicator_of_mem hb]
        exact (le_div_iff₀ hRP).mpr (by
          simpa only [one_mul] using pow_le_pow_left₀ hR.le hq.le 128)
      · simp only [f,Set.indicator_of_notMem hb]
        positivity
    have hh := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => hfn (r.insertNth z v)) hi
      (Filter.Eventually.of_forall hpoint)
    rw [integral_div] at hh
    exact hh.trans ((div_le_div_of_nonneg_right
      (gaussianPoint_quadratic128_le hd (K v) (hsym v) (htr v)) hRP.le).trans_eq (by ring))
  have hwhole : (∫v, f v ∂gaussianSample d (n+1)) ≤
      ((2*(514 : ℝ)^128/(d : ℝ)^64)/R^128)*
        ∫v, ‖K v‖^128 ∂gaussianSample d n := by
    change (∫v, f v ∂Measure.pi (fun _ : Fin (n+1) => gaussianPoint d))≤_
    rw [integral_pi_insertNth f hf hfbd r]
    have hh := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun v => integral_nonneg fun z => hfn (r.insertNth z v))
      (hInt.const_mul ((2*(514 : ℝ)^128/(d : ℝ)^64)/R^128))
      (Filter.Eventually.of_forall hinner)
    simpa only [gaussianSample, integral_const_mul] using hh
  exact ((integrable_bounded hf hfbd).measure_le_integral
    (Filter.Eventually.of_forall hfn) (fun v hv => by
      have hh : v∈B := hv
      simp [f,hh])).trans
      (ENNReal.ofReal_le_ofReal hwhole)

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `fresh_quadratic_max` -/

section

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option maxRecDepth 10000

namespace EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate
variable {d n : ℕ}

private theorem scalar_radius_ratio_le {D F : ℝ} (hD : 0< D) (hF : 0< F) :
    ((2*(514 : ℝ)^128/D^64)/(8192*F*D^(-7/16 : ℝ))^128)*
      (D*(4*F)^128) ≤ 1/D^7 := by
  have hp : (D^(-7/16 : ℝ))^128 = 1/D^56 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hD.le]
    norm_num
  have hcalc (a b c e : ℝ) (hc : c≠0) :
      ((a*b^128/D^64)/(c*F*D^(-7/16 : ℝ))^128)*(D*(e*F)^128) =
        ((a*b^128*e^128)/c^128)/D^7 := by
    simp only [mul_pow,hp]
    field_simp

  rw [hcalc 2 514 8192 4 (by norm_num)]
  have hconst : (2*(514 : ℝ)^128*4^128)/8192^128 ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ)<8192^128)).mpr
    have ht : (2 : ℝ)≤2^128 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤2) (by decide : 1≤128)
    calc
      _ ≤ (2 : ℝ)^128*1024^128*4^128 := by
        gcongr
        norm_num
      _ = 8192^128 := by
        rw [←mul_pow,←mul_pow]
        norm_num only [show (2*1024*4 : ℝ)=8192 by norm_num]
  exact div_le_div_of_nonneg_right hconst (pow_nonneg hD.le 7)

/-- A sharp single fresh coefficient gate. The source norm moment is evaluated
on the literal smaller sample, before adding the independent tested row. -/
theorem freshQuadratic_failure_le_inverse_seventh (hd : 0< d)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace=0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n))
    {F : ℝ} (hF : 0< F)
    (hmom : (∫v, ‖K v‖^128 ∂gaussianSample d n) ≤ (d : ℝ)*(4*F)^128)
    (r : Fin (n+1)) :
    gaussianSample d (n+1) {v | 8192*F*(d : ℝ)^(-7/16 : ℝ) < |freshQuadratic K r v|} ≤
      ENNReal.ofReal (1/(d : ℝ)^7) := by
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  apply (freshQuadratic_failure_le hd K hK hsym htr hInt r (by positivity)).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left hmom (by positivity)).trans
  exact scalar_radius_ratio_le hdR hF

/-- All fresh-row coefficients are controlled at once. Their source matrices
share data; only each tested row is separated by exact product integration. -/
theorem freshQuadratic_max_failure_le (hd : 0< d)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace=0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n))
    {F : ℝ} (hF : 0< F)
    (hmom : (∫v, ‖K v‖^128 ∂gaussianSample d n) ≤ (d : ℝ)*(4*F)^128)
    (hm : (n+1 : ℝ)≤(d : ℝ)^2) :
    gaussianSample d (n+1) {v | ∃r, 8192*F*(d : ℝ)^(-7/16 : ℝ) < |freshQuadratic K r v|} ≤
      ENNReal.ofReal (1/(d : ℝ)^5) := by
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  rw [show {v | ∃r, 8192*F*(d : ℝ)^(-7/16 : ℝ) < |freshQuadratic K r v|}=
      ⋃r, {v | 8192*F*(d : ℝ)^(-7/16 : ℝ) < |freshQuadratic K r v|} by ext v;simp]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum fun r _ =>
    freshQuadratic_failure_le_inverse_seventh hd K hK hsym htr hInt hF hmom r).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←ENNReal.ofReal_natCast]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [←ENNReal.ofReal_mul (by positivity : (0 : ℝ)≤ n+1)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (d : ℝ)^2*(1/(d : ℝ)^7) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 1/(d : ℝ)^5 := by field_simp

theorem freshQuadratic_max_failure_le_share (hd : 0< d)
    (K : (Fin n → Fin d → ℝ) → Mat d) (hK : Measurable K)
    (hsym : ∀v, (K v).IsSymm) (htr : ∀v, (K v).trace=0)
    (hInt : Integrable (fun v => ‖K v‖^128) (gaussianSample d n))
    {F : ℝ} (hF : 0< F)
    (hmom : (∫v, ‖K v‖^128 ∂gaussianSample d n) ≤ (d : ℝ)*(4*F)^128)
    (hm : (n+1 : ℝ)≤(d : ℝ)^2) (b : ℕ) (hb : 0< b) (hbd : (b : ℝ)≤(d : ℝ)^3) :
    gaussianSample d (n+1) {v | ∃r, 8192*F*(d : ℝ)^(-7/16 : ℝ) < |freshQuadratic K r v|} ≤
      ENNReal.ofReal (1/((b : ℝ)*(d : ℝ)^2)) := by
  apply (freshQuadratic_max_failure_le hd K hK hsym htr hInt hF hmom hm).trans
  apply ENNReal.ofReal_le_ofReal
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hbR : (0 : ℝ)< b := Nat.cast_pos.mpr hb
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hbd (sq_nonneg (d : ℝ))]

end EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

end

/-! ## `long_core` -/

section

/-!
# Literal core interface for the vertical long-cap scaffold

The core estimate is an unproved proposition. Only the conditional assembly
to the unchanged original target is proved here. No inhabitant is supplied,
and neither original admitted long-cap comparison is invoked.
-/

open Matrix Polynomial Filter MeasureTheory Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong
open VerticalLongNormalOccupied Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution
  CompressedLiftGram MPInverse MPInsertion VerticalInverse GramRankOne
  HorizontalSpaceSupport SourceSchurBudget VerticalRawEvaluation
  VerticalLongFiniteCoefficients VerticalRootPairGramWick.FreeInterval

/-- The only probability estimate still needed by the full-fresh route.
The source gate, spectral gate, cutoff, and budgets are the original ones. -/
def FullFreshCoreEstimate (ε : ℝ) (m : ℕ → ℕ) (γ : ℕ → ℝ) (κ C r : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (H : FramedCombination) (N Dv : ℕ) (A RH : ℝ),
    HorizontalBudget H Dv A → 0 ≤ A → 0 ≤ RH →
    (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
    gaussianSample d (m d) {v | QFBound (evaluateFramed v H) RH ∧
      QFBound (offdiagGram v - (1+γ d) • (1 : Mat (m d)))
        (2 * Real.sqrt (γ d) * (1001/1000 : ℝ)) ∧
      ¬ QFBound (fullFreshCore H v (γ d) (mpLongInverseCap κ d N-2))
        (C * (rawGraphNoise d (sharpenedTraceOrder ε d) N Dv A +
          (1+RH) * tailEnvelope r N))} ≤ ENNReal.ofReal (7 / (128 * (d : ℝ)^2))

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong

end

/-! ## `long_creation_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy

variable {d m : ℕ} {B : Type} [Fintype B]

/-- Contract one creation slot while preserving all remaining coefficient
labels. In particular, row masks may remain in the field until the final
global divergence; no separate sum-of-rows estimate is needed. -/
noncomputable def contractCreationField
    (H : (Fin m × Fin d) → ((Fin m × Fin d) × B) → SamplePoly d m) :
    (Fin m × Fin d) → B → SamplePoly d m :=
  fun i b => divergencePolynomial d H (i, b)

omit [Fintype B] in
theorem contractCreationField_mem_chaos (D : ℕ)
    (H : (Fin m × Fin d) → ((Fin m × Fin d) × B) → SamplePoly d m)
    (hH : ∀ i b, H i b ∈ chaosSubmodule d D) (i : Fin m × Fin d) (b : B) :
    contractCreationField H i b ∈ chaosSubmodule d (D+1) :=
  divergence_mem_chaos d D H hH (i,b)

theorem contractCreationField_energy
    (H : (Fin m × Fin d) → ((Fin m × Fin d) × B) → SamplePoly d m) :
    fieldEnergyPolynomial (contractCreationField H) = divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial, contractCreationField, divergenceEnergyPolynomial,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

/-- Two global creation contractions gain exactly two powers of the
coordinate variance in Hilbert energy, independently of the sample count.
Any literal row, output and source-occupancy masks remain inside H. -/
theorem twiceCreation_moment_le (D : ℕ)
    (H : (Fin m × Fin d) → ((Fin m × Fin d) × B) → SamplePoly d m)
    (hH : ∀ i b, H i b ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (contractCreationField H) ^ q) ≤
      (64 * (q : ℝ)^2 * (D+2 : ℝ)^2 / (d : ℝ)^2)^q *
        expectation d m (fieldEnergyPolynomial H ^ q) := by
  let C : ℝ := 8 * (q : ℝ) * (D+2 : ℝ) / d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h0 := divergence_chaos_moment_le D H hH q
  have h1 := divergence_chaos_moment_le (D+1) (contractCreationField H)
    (contractCreationField_mem_chaos D H hH) q
  have hE : 0 ≤ expectation d m (fieldEnergyPolynomial H ^ q) := by
    apply expectation_nonneg
    intro v
    simp only [map_pow, eval_fieldEnergyPolynomial]
    positivity
  have h0' : expectation d m (divergenceEnergyPolynomial d H ^ q) ≤
      C^q * expectation d m (fieldEnergyPolynomial H ^ q) := by
    apply h0.trans
    apply mul_le_mul_of_nonneg_right _ hE
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    gcongr
    norm_num
  have h1' : expectation d m (divergenceEnergyPolynomial d (contractCreationField H) ^ q) ≤
      C^q * expectation d m (divergenceEnergyPolynomial d H ^ q) := by
    simpa only [contractCreationField_energy, Nat.cast_add, Nat.cast_one,
      show (D : ℝ)+1+1 = (D : ℝ)+2 by ring, C] using h1
  have hcoef : C*C = 64 * (q : ℝ)^2 * (D+2 : ℝ)^2 / (d : ℝ)^2 := by
    dsimp [C]
    ring
  calc
    _ ≤ C^q * (C^q * expectation d m (fieldEnergyPolynomial H ^ q)) :=
      h1'.trans (mul_le_mul_of_nonneg_left h0' (pow_nonneg hC q))
    _ = (C*C)^q * expectation d m (fieldEnergyPolynomial H ^ q) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hcoef]

/-- Four global creation contractions retain the literal masks and all
source derivatives. The d^-4 energy factor is obtained before bounding
the coefficient field, so a coefficient energy of size m costs only m/d^4. -/
theorem fourfoldCreation_moment_le (D : ℕ)
    (H : (Fin m × Fin d) →
      ((Fin m × Fin d) × ((Fin m × Fin d) × ((Fin m × Fin d) × B))) →
        SamplePoly d m)
    (hH : ∀ i b, H i b ∈ chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d
      (contractCreationField (contractCreationField (contractCreationField H))) ^ q) ≤
      (4096 * (q : ℝ)^4 * (D+4 : ℝ)^4 / (d : ℝ)^4)^q *
        expectation d m (fieldEnergyPolynomial H ^ q) := by
  let C : ℝ := 8 * (q : ℝ) * (D+4 : ℝ) / d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcap (L : ℕ) (hL : L+1 ≤ D+4) :
      (8 * (q : ℝ) * (L+1 : ℝ) / d)^q ≤ C^q := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [C]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
        (by positivity : (0 : ℝ) ≤ 8*(q : ℝ))) (Nat.cast_nonneg d)
  have hstep {A : Type} [Fintype A] (L : ℕ)
      (F : (Fin m × Fin d) → A → SamplePoly d m)
      (hF : ∀ i a, F i a ∈ chaosSubmodule d L) (hL : L+1 ≤ D+4) :
      expectation d m (divergenceEnergyPolynomial d F ^ q) ≤
        C^q * expectation d m (fieldEnergyPolynomial F ^ q) := by
    apply (divergence_chaos_moment_le L F hF q).trans
    apply mul_le_mul_of_nonneg_right (hcap L hL)
    apply expectation_nonneg
    intro v
    simp only [map_pow, eval_fieldEnergyPolynomial]
    positivity
  have hH1 := contractCreationField_mem_chaos D H hH
  have hH2 := contractCreationField_mem_chaos (D+1) (contractCreationField H) hH1
  have hH3 := contractCreationField_mem_chaos (D+1+1)
    (contractCreationField (contractCreationField H)) hH2
  have h0 := hstep (A := (Fin m × Fin d) × ((Fin m × Fin d) × ((Fin m × Fin d) × B)))
    D H hH (by omega)
  have h1 := hstep (A := (Fin m × Fin d) × ((Fin m × Fin d) × B))
    (D+1) (contractCreationField H) hH1 (by omega)
  have h2 := hstep (A := (Fin m × Fin d) × B)
    (D+1+1) (contractCreationField (contractCreationField H)) hH2 (by omega)
  have h3 := hstep (A := B) (D+1+1+1)
    (contractCreationField (contractCreationField (contractCreationField H))) hH3 (by omega)
  simp only [contractCreationField_energy] at h1 h2 h3
  have hcoef : C*C*C*C = 4096 * (q : ℝ)^4 * (D+4 : ℝ)^4 / (d : ℝ)^4 := by
    dsimp [C]
    ring
  calc
    _ ≤ C^q * (C^q * (C^q * (C^q * expectation d m (fieldEnergyPolynomial H ^ q)))) :=
      h3.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg hC q)))
          (pow_nonneg hC q))) (pow_nonneg hC q))
    _ = (C*C*C*C)^q * expectation d m (fieldEnergyPolynomial H ^ q) := by
      simp only [mul_pow, mul_assoc]
    _ = _ := by rw [hcoef]

end EllipsoidFitting.Graph.GaussianCreationMoment

end

/-! ## `long_double_metadata` -/

section

open Matrix MeasureTheory Filter Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit
open OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion OriginalEstimatesProof HorizontalMPEvolution MPInverse
  VerticalLongFiniteCoefficients VerticalCoarseEnvelope

/-- Any fixed polynomial source-moment cost is absorbed at the true
logarithmic cap, uniformly in the original N/source-size budget. The
failure reserve is exactly 1/128. -/
theorem eventually_doubleHit_polynomial_metadata (κ c : ℝ) (k : ℕ)
    (hκ : 0≤κ) (hc : 0≤ c) :
    ∀ᶠ d : ℕ in atTop, ∀ N Dv : ℕ,
      (rawVertexBudget N Dv : ℝ) ≤ Real.log (d : ℝ) →
      0< d ∧
      (2*(fixedWordCoreBase (32*(Dv+mpLongInverseCap κ d N+2)) : ℝ))/d≤1/2 ∧
      primitiveFrobConstant^32*(mpLongInverseCap κ d N+1 : ℝ)^80*
        (c*(Dv+mpLongInverseCap κ d N+2 : ℝ)^k)^32≤(d : ℝ)/128 := by
  let C : ℝ := primitiveFrobConstant^32*(κ+3)^80*(c*(κ+5)^k)^32
  have hs := (((Real.isLittleO_pow_log_id_atTop (n:=80+32*k)).const_mul_left (128*C)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠ d : ℕ in atTop, 1≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_finiteCoefficient_metadata κ hκ]
    with d hs hl hmeta N Dv hbudget
  obtain ⟨hd,_hdim,hsmall,_hnum⟩ := hmeta N Dv hbudget
  have hdR : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hdim : 128*C*Real.log (d : ℝ)^(80+32*k)≤(d : ℝ) :=
    (le_abs_self _).trans (by
      simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR.le] using hs)
  have hcap := mpLongInverseCap_le_log_multiple_of_budget hκ hl hbudget
  have hDv : (Dv : ℝ)≤ Real.log (d : ℝ) := by
    unfold rawVertexBudget at hbudget
    push_cast at hbudget
    nlinarith only [hbudget,Nat.cast_nonneg N (α:=ℝ)]
  have hcap1 : (mpLongInverseCap κ d N+1 : ℝ)≤(κ+3)*Real.log (d : ℝ) := by
    nlinarith only [hcap,hl]
  have hW : (Dv+mpLongInverseCap κ d N+2 : ℝ)≤(κ+5)*Real.log (d : ℝ) := by
    nlinarith only [hDv,hcap,hl]
  have hnum : primitiveFrobConstant^32*(mpLongInverseCap κ d N+1 : ℝ)^80*
      (c*(Dv+mpLongInverseCap κ d N+2 : ℝ)^k)^32≤ C*Real.log (d : ℝ)^(80+32*k) := by
    calc
      _ ≤ primitiveFrobConstant^32*((κ+3)*Real.log (d : ℝ))^80*
          (c*((κ+5)*Real.log (d : ℝ))^k)^32 := by gcongr
      _ = _ := by
        have hinner : (c*((κ+5)*Real.log (d : ℝ))^k)^32=
            (c*(κ+5)^k)^32*(Real.log (d : ℝ)^k)^32 := by
          rw [mul_pow (κ+5) (Real.log (d : ℝ)) k,
            show c*((κ+5)^k*Real.log (d : ℝ)^k)=(c*(κ+5)^k)*Real.log (d : ℝ)^k
              by simp only [mul_assoc],mul_pow]
        have he : Real.log (d : ℝ)^(80+32*k)=
            Real.log (d : ℝ)^80*(Real.log (d : ℝ)^k)^32 := by
          rw [←pow_mul,←pow_add,Nat.mul_comm k 32]
        rw [he,hinner,mul_pow (κ+3) (Real.log (d : ℝ)) 80]
        dsimp only [C]
        ring
  refine ⟨hd,hsmall,?_⟩
  apply (le_div_iff₀ (by norm_num : (0 : ℝ)<128)).mpr
  calc
    _ ≤ (C*Real.log (d : ℝ)^(80+32*k))*128 := mul_le_mul_of_nonneg_right hnum (by norm_num)
    _ = 128*C*Real.log (d : ℝ)^(80+32*k) := by ring
    _ ≤ _ := hdim

end EllipsoidFitting.Graph.RemainingScaffold.VerticalLong.DoubleHit

end

/-! ## `long_masked_creation_moment` -/

section

open Polynomial MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.GaussianCreationMoment
open GaussianMehler GaussianPolynomialEnergy
variable {d m : ℕ} {B : Type} [Fintype B]

/-- The next creation coordinate is prescribed by the output label, and
the literal row is kept for subsequent same-row contractions. -/
noncomputable def rowSelectedCreationField
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    (Fin m × Fin d) → (Fin m × B) → SamplePoly d m :=
  fun p rb => if p=(rb.1,sel rb.2) then divergencePolynomial d H rb else 0

/-- The final creation coordinate is prescribed by the output; its global
divergence sums the fresh row without a sample-count Cauchy loss. -/
noncomputable def globalSelectedCreationField
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    (Fin m × Fin d) → B → SamplePoly d m :=
  fun p b => if p.2=sel b then divergencePolynomial d H (p.1,b) else 0

theorem rowSelectedCreationField_energy
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    fieldEnergyPolynomial (rowSelectedCreationField H sel)=divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial,rowSelectedCreationField,ite_pow,zero_pow (by decide : 2≠0),
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,divergenceEnergyPolynomial]

theorem globalSelectedCreationField_energy
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) :
    fieldEnergyPolynomial (globalSelectedCreationField H sel)=divergenceEnergyPolynomial d H := by
  simp only [fieldEnergyPolynomial,globalSelectedCreationField,Fintype.sum_prod_type,
    ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    divergenceEnergyPolynomial]
  rw [Finset.sum_comm]

omit [Fintype B] in
theorem rowSelectedCreationField_mem_chaos (D : ℕ)
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m)
    (hH : ∀p b, H p b∈chaosSubmodule d D) (sel : B → Fin d)
    (p : Fin m × Fin d) (rb : Fin m × B) :
    rowSelectedCreationField H sel p rb∈chaosSubmodule d (D+1) := by
  unfold rowSelectedCreationField
  split_ifs
  · exact divergence_mem_chaos d D H hH rb
  · exact Submodule.zero_mem _

omit [Fintype B] in
theorem globalSelectedCreationField_mem_chaos (D : ℕ)
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m)
    (hH : ∀p b, H p b∈chaosSubmodule d D) (sel : B → Fin d)
    (p : Fin m × Fin d) (b : B) :
    globalSelectedCreationField H sel p b∈chaosSubmodule d (D+1) := by
  unfold globalSelectedCreationField
  split_ifs
  · exact divergence_mem_chaos d D H hH (p.1,b)
  · exact Submodule.zero_mem _

omit [Fintype B] in
theorem rowSelectedCreationField_divergence
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d)
    (r : Fin m) (b : B) :
    divergencePolynomial d (rowSelectedCreationField H sel) (r,b)=
      creationOperator d (r,sel b) (divergencePolynomial d H (r,b)) := by
  unfold divergencePolynomial
  rw [Finset.sum_eq_single (r,sel b)]
  · simp only [rowSelectedCreationField,ite_true]
    rfl
  · intro p _ hp
    simp only [rowSelectedCreationField,ite_eq_right hp,map_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

omit [Fintype B] in
theorem globalSelectedCreationField_divergence
    (H : (Fin m × Fin d) → (Fin m × B) → SamplePoly d m) (sel : B → Fin d) (b : B) :
    divergencePolynomial d (globalSelectedCreationField H sel) b=
      ∑r : Fin m, creationOperator d (r,sel b) (divergencePolynomial d H (r,b)) := by
  simp only [divergencePolynomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (sel b)]
  · simp only [globalSelectedCreationField,ite_true]
    simp only [divergencePolynomial,Fintype.sum_prod_type]
  · intro a _ ha
    simp only [globalSelectedCreationField,ite_eq_right ha,map_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

noncomputable def sameRowFourthFirstField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × (Fin d × Fin d))) → SamplePoly d m :=
  rowField (fun r v uab => F r uab.2.1 uab.2.2 uab.1 v)

noncomputable def sameRowFourthSecondField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowField (fun r u ab => divergencePolynomial d (sameRowFourthFirstField F) (r,(u,ab)))

noncomputable def sameRowFourthThirdField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin m × (Fin d × Fin d)) → SamplePoly d m :=
  rowSelectedCreationField (sameRowFourthSecondField F) Prod.snd

noncomputable def sameRowFourthLastField
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    (Fin m × Fin d) → (Fin d × Fin d) → SamplePoly d m :=
  globalSelectedCreationField (sameRowFourthThirdField F) Prod.fst

theorem sameRowFourthFirstField_energy
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (sameRowFourthFirstField F)=
      ∑r : Fin m, ∑a : Fin d, ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2 := by
  rw [sameRowFourthFirstField,rowField_energy]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem sameRowFourthSecondField_energy
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) :
    fieldEnergyPolynomial (sameRowFourthSecondField F)=
      divergenceEnergyPolynomial d (sameRowFourthFirstField F) := by
  rw [sameRowFourthSecondField,rowField_energy]
  simp only [divergenceEnergyPolynomial,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

theorem sameRowFourth_divergence
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m) (a b : Fin d) :
    divergencePolynomial d (sameRowFourthLastField F) (a,b)=
      ∑r : Fin m, creationOperator d (r,a) (creationOperator d (r,b)
        (∑u : Fin d, ∑v : Fin d, creationOperator d (r,u)
          (creationOperator d (r,v) (F r a b u v)))) := by
  simp only [sameRowFourthLastField,globalSelectedCreationField_divergence,
    sameRowFourthThirdField,rowSelectedCreationField_divergence,
    sameRowFourthSecondField,rowField_divergence,
    sameRowFourthFirstField,map_sum]

/-- The exact fresh-row fourth-creation branch gains d^-4 in energy;
both output-coordinate masks remain in F before its Hilbert norm is taken. -/
theorem sameRowFourthCreation_moment_le (D : ℕ)
    (F : Fin m → Fin d → Fin d → Fin d → Fin d → SamplePoly d m)
    (hF : ∀r a b u v, F r a b u v∈chaosSubmodule d D) (q : ℕ) :
    expectation d m (divergenceEnergyPolynomial d (sameRowFourthLastField F)^q) ≤
      (4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4)^q *
        expectation d m ((∑r : Fin m, ∑a : Fin d, ∑b : Fin d,
          ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
  let C : ℝ := 8*(q : ℝ)*(D+4 : ℝ)/d
  have hC : 0≤ C := by dsimp [C]; positivity
  have h0 : ∀p b, sameRowFourthFirstField F p b∈chaosSubmodule d D := by
    apply rowField_mem_chaos
    intro r v uab
    exact hF _ _ _ _ _
  have h1 : ∀p b, sameRowFourthSecondField F p b∈chaosSubmodule d (D+1) := by
    apply rowField_mem_chaos
    intro r u ab
    exact divergence_mem_chaos d D _ h0 _
  have h2 := rowSelectedCreationField_mem_chaos (D+1) _ h1 Prod.snd
  have h3 := globalSelectedCreationField_mem_chaos (D+1+1) _ h2 Prod.fst
  have hstep {A : Type} [Fintype A] (L : ℕ)
      (H : (Fin m × Fin d) → A → SamplePoly d m)
      (hH : ∀p b, H p b∈chaosSubmodule d L) (hL : L+1≤ D+4) :
      expectation d m (divergenceEnergyPolynomial d H^q) ≤
        C^q*expectation d m (fieldEnergyPolynomial H^q) := by
    apply (divergence_chaos_moment_le L H hH q).trans
    apply mul_le_mul_of_nonneg_right
    · apply pow_le_pow_left₀ (by positivity)
      dsimp [C]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hL)
          (by positivity : (0 : ℝ)≤8*(q : ℝ))) (Nat.cast_nonneg d)
    · apply expectation_nonneg
      intro v
      simp only [map_pow,eval_fieldEnergyPolynomial]
      positivity
  have hs0 := hstep D (sameRowFourthFirstField F) h0 (by omega)
  have hs1 := hstep (D+1) (sameRowFourthSecondField F) h1 (by omega)
  have hs2 := hstep (D+1+1) (sameRowFourthThirdField F) h2 (by omega)
  have hs3 := hstep (D+1+1+1) (sameRowFourthLastField F) h3 (by omega)
  rw [sameRowFourthFirstField_energy] at hs0
  rw [sameRowFourthSecondField_energy] at hs1
  simp only [sameRowFourthThirdField,rowSelectedCreationField_energy] at hs2
  simp only [sameRowFourthLastField,globalSelectedCreationField_energy] at hs3
  have hcoef : C*C*C*C=4096*(q : ℝ)^4*(D+4 : ℝ)^4/(d : ℝ)^4 := by dsimp [C]; ring
  calc
    _ ≤ C^q*(C^q*(C^q*(C^q*expectation d m ((∑r : Fin m, ∑a : Fin d,
        ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q)))) :=
      hs3.trans (mul_le_mul_of_nonneg_left
        (hs2.trans (mul_le_mul_of_nonneg_left
          (hs1.trans (mul_le_mul_of_nonneg_left hs0 (pow_nonneg hC q)))
          (pow_nonneg hC q))) (pow_nonneg hC q))
    _ = (C*C*C*C)^q*expectation d m ((∑r : Fin m, ∑a : Fin d,
        ∑b : Fin d, ∑u : Fin d, ∑v : Fin d, F r a b u v^2)^q) := by
      simp only [mul_pow,mul_assoc]
    _ = _ := by rw [hcoef]

end EllipsoidFitting.Graph.GaussianCreationMoment

end
