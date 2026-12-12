import graph.offdiag.gram.random_trace_covariance
import graph.offdiag.schur.random.centered_norm_moment
import Mathlib.Probability.Moments.Variance
import graph.offdiag.schur.endpoint.random_centered_gaussian_moment
import graph.offdiag.schur.endpoint.terminal

/-!
# Centered inverse probability

This module collects the following parts, each in its own section:

- `trace_chebyshev`
- `centered_inverse_probability`: The genuine random-centered inverse Schur bound, uniformly over the original auxiliary cutoff. Fixed deterministic centering is a separate ordinary Gram fluctuation problem.
-/

/-! ## `trace_chebyshev` -/

section

open MeasureTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {d m : ℕ}

/-- The expectation of the SAME original random ordinary-Gram trace scalar. -/
noncomputable def schurRandomTraceMean (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∫v : Fin m  →  Fin d  →  ℝ, schurRandomTraceCenter v p ∂gaussianSample d m

noncomputable def schurRandomTraceDeviation (d m : ℕ) (p : ℝ[X])
    (v : Fin m  →  Fin d  →  ℝ) : ℝ :=
  schurRandomTraceCenter v p - schurRandomTraceMean d m p

/-- Literal variance about the ACTUAL expectation, with no supplied bound. -/
noncomputable def schurRandomTraceVariance (d m : ℕ) (p : ℝ[X]) : ℝ :=
  ∫v : Fin m  →  Fin d  →  ℝ,
    (schurRandomTraceDeviation d m p v)^2 ∂gaussianSample d m

theorem schurRandomTraceDeviation_isPolyFn (p : ℝ[X]) :
    IsPolyFn (fun v : Fin m  →  Fin d  →  ℝ => schurRandomTraceDeviation d m p v) := by
  simpa only [schurRandomTraceDeviation, sub_eq_add_neg] using
    (schurRandomTraceCenter_isPolyFn (d := d) (m := m) p).add
      (IsPolyFn.const (-(schurRandomTraceMean d m p)))

theorem schurRandomTraceDeviation_square_integrable (p : ℝ[X]) :
    Integrable (fun v : Fin m  →  Fin d  →  ℝ =>
      (schurRandomTraceDeviation d m p v)^2) (gaussianSample d m) :=
  ((schurRandomTraceDeviation_isPolyFn (d := d) (m := m) p).pow 2).integrable

theorem schurRandomTraceVariance_nonneg (p : ℝ[X]) :
    0  ≤  schurRandomTraceVariance d m p :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- The integral definition is the standard variance of this exact random
variable, rather than a surrogate graph or coefficient variance. -/
theorem schurRandomTraceVariance_eq_variance (p : ℝ[X]) :
    schurRandomTraceVariance d m p =
      ProbabilityTheory.variance (fun v : Fin m  →  Fin d  →  ℝ =>
        schurRandomTraceCenter v p) (gaussianSample d m) := by
  have hmeas : AEMeasurable (fun v : Fin m  →  Fin d  →  ℝ =>
      schurRandomTraceCenter v p) (gaussianSample d m) :=
    ((schurRandomTraceCenter_isPolyFn (d := d) (m := m) p).integrable).aestronglyMeasurable.aemeasurable
  have h := ProbabilityTheory.variance_eq_integral hmeas
  simpa only [schurRandomTraceVariance, schurRandomTraceDeviation,
    schurRandomTraceMean] using h.symm

/-- Chebyshev for the actual scalar. Polynomial square integrability is
proved above; the right side is its actual variance, not an assumed rate. -/
theorem schurRandomTraceCenter_chebyshev (p : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      t  ≤  |schurRandomTraceCenter v p - schurRandomTraceMean d m p|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p / t^2) := by
  have ht2 : 0 < t^2 := by positivity
  have hi : Integrable (fun v : Fin m  →  Fin d  →  ℝ =>
      (schurRandomTraceDeviation d m p v)^2 / t^2) (gaussianSample d m) :=
    (schurRandomTraceDeviation_square_integrable (d := d) (m := m) p).div_const _
  have hsub (v : Fin m  →  Fin d  →  ℝ)
      (hv : t  ≤  |schurRandomTraceDeviation d m p v|) :
      1  ≤  (schurRandomTraceDeviation d m p v)^2 / t^2 := by
    apply (le_div_iff₀ ht2).mpr
    simpa only [one_mul, sq_abs] using pow_le_pow_left₀ ht.le hv 2
  change gaussianSample d m {v | t  ≤  |schurRandomTraceDeviation d m p v|}  ≤  _
  calc
    _  ≤  ENNReal.ofReal (∫v : Fin m  →  Fin d  →  ℝ,
        (schurRandomTraceDeviation d m p v)^2 / t^2 ∂gaussianSample d m) :=
      hi.measure_le_integral
        (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) ht2.le)) hsub
    _ = _ := by
      simpa only [schurRandomTraceVariance] using congrArg ENNReal.ofReal
        (integral_div (μ := gaussianSample d m) (t^2)
          (fun v : Fin m  →  Fin d  →  ℝ => (schurRandomTraceDeviation d m p v)^2))

theorem schurRandomTraceCenter_strict_tail_le_variance (p : ℝ[X])
    {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      t < |schurRandomTraceCenter v p - schurRandomTraceMean d m p|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p / t^2) := by
  apply (measure_mono (show
    {v : Fin m  →  Fin d  →  ℝ |
      t < |schurRandomTraceCenter v p - schurRandomTraceMean d m p|} ⊆
    {v | t  ≤  |schurRandomTraceCenter v p - schurRandomTraceMean d m p|} from ?_)).trans
      (schurRandomTraceCenter_chebyshev (d := d) (m := m) p ht)
  intro v hv
  change t < |schurRandomTraceCenter v p - schurRandomTraceMean d m p| at hv
  exact hv.le

/-- The exact deterministic bias is paid in the event radius. No assertion
that the expectation equals beta is used. -/
theorem schurRandomTraceCenter_bias_failure_subset (p : ℝ[X]) (t β : ℝ) :
    {v : Fin m  →  Fin d  →  ℝ |
      t + |schurRandomTraceMean d m p - β|  ≤  |schurRandomTraceCenter v p - β|} ⊆
      {v | t  ≤  |schurRandomTraceCenter v p - schurRandomTraceMean d m p|} := by
  intro v hv
  have htriangle : |schurRandomTraceCenter v p - β|  ≤ 
      |schurRandomTraceCenter v p - schurRandomTraceMean d m p| +
        |schurRandomTraceMean d m p - β| := by
    calc
      _ = |(schurRandomTraceCenter v p - schurRandomTraceMean d m p) +
          (schurRandomTraceMean d m p - β)| := by congr 1; ring
      _  ≤  _ := abs_add_le _ _
  exact le_of_add_le_add_right (hv.trans htriangle)

theorem schurRandomTraceCenter_bias_tail_le_variance (p : ℝ[X])
    (β : ℝ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      t + |schurRandomTraceMean d m p - β|  ≤  |schurRandomTraceCenter v p - β|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p / t^2) :=
  (measure_mono (schurRandomTraceCenter_bias_failure_subset (d := d) (m := m) p t β)).trans
    (schurRandomTraceCenter_chebyshev (d := d) (m := m) p ht)

theorem schurRandomTraceCenter_strict_bias_tail_le_variance (p : ℝ[X])
    (β : ℝ) {t : ℝ} (ht : 0 < t) :
    gaussianSample d m {v : Fin m  →  Fin d  →  ℝ |
      t + |schurRandomTraceMean d m p - β| < |schurRandomTraceCenter v p - β|}  ≤ 
      ENNReal.ofReal (schurRandomTraceVariance d m p / t^2) := by
  apply (measure_mono (show
    {v : Fin m  →  Fin d  →  ℝ |
      t + |schurRandomTraceMean d m p - β| < |schurRandomTraceCenter v p - β|} ⊆
    {v | t + |schurRandomTraceMean d m p - β|  ≤  |schurRandomTraceCenter v p - β|} from ?_)).trans
      (schurRandomTraceCenter_bias_tail_le_variance (d := d) (m := m) p β ht)
  intro v hv
  change t + |schurRandomTraceMean d m p - β| < |schurRandomTraceCenter v p - β| at hv
  exact hv.le

noncomputable local instance randomTraceChebyshevClosedLabelsFintype (k d m : ℕ) :
    Fintype (OrdinaryCenteredTrace.ClosedLabels k d m) := Fintype.ofFinite _

/-- Exact attachment to the existing original-coordinate covariance
identity. Both coefficient signs remain in the complete finite sum. This
is an equality, with no numerical rate or pairing-count claim. -/
theorem schurRandomTraceVariance_eq_survivor_sum (p : ℝ[X]) :
    schurRandomTraceVariance d m p =
      (2*(d : ℝ)⁻¹^2)^2 *
        (∑a : Fin (p.natDegree+1), ∑b : Fin (p.natDegree+1),
          (p.coeff a.val * p.coeff b.val) *
            (∑x : OrdinaryCenteredTrace.ClosedLabels a.val d m,
              ∑y : OrdinaryCenteredTrace.ClosedLabels b.val d m,
                OrdinaryCenteredTrace.survivorKernel x y)) := by
  simpa only [schurRandomTraceVariance, schurRandomTraceDeviation,
    schurRandomTraceMean, pow_two] using
      OrdinaryCenteredTrace.integral_randomTraceCenter_covariance_eq_survivor_sum
        (d := d) (m := m) p p

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `centered_inverse_probability` -/

section

/-! The genuine random-centered inverse Schur bound, uniformly over the
original auxiliary cutoff. Fixed deterministic centering is a separate
ordinary Gram fluctuation problem. -/
open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open GramRankOne OriginalEstimatesProof Quantitative MPInverse
open SchurEndpointPhysical.EndpointRowDecoder
variable {d m : ℕ}

@[irreducible] noncomputable def schurRandomCenteredInverseRadius : ℝ :=(2 : ℝ)^6718

theorem schurRandomCenteredInverseRadius_pos : 0 < schurRandomCenteredInverseRadius :=by
  unfold schurRandomCenteredInverseRadius
  positivity

private theorem schurRandomCentered_dimension_scale (d q : ℕ) (hd : 0 < d) :
    (d : ℝ)^((1 : ℤ)-(q : ℤ))=
      (d : ℝ)*((d : ℝ)^(-1/2 : ℝ))^(2*q) :=by
  have hdR : (0 : ℝ)< d :=by exact_mod_cast hd
  calc
    _ =(d : ℝ)^((1 : ℝ)-(q : ℝ)) :=by
      rw [←Real.rpow_intCast]
      congr 1
      push_cast
      ring
    _ =(d : ℝ)^((1 : ℝ)+(-1/2 : ℝ)*((2*q : ℕ) : ℝ)) :=by
      congr 1
      push_cast
      ring
    _ =(d : ℝ)*(d : ℝ)^((-1/2 : ℝ)*((2*q : ℕ) : ℝ)) :=by
      rw [Real.rpow_add hdR,Real.rpow_one]
    _ =_ :=by rw [Real.rpow_mul_natCast hdR.le]

set_option exponentiation.threshold 13430 in
theorem integral_schurRandomCenteredInverse_norm_even_le
    (d m q L : ℕ) (hq : 0 < q) (hd : 2000≤ d) (hm : 0 < m) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hsmall : (2 : ℝ)^172668*
      (endpointTerminalPool (2*q) (4*(2*q)*(L+1)))^322/(d : ℝ)≤1/2) :
    (∫v : Fin m→ Fin d→ℝ,‖schurRandomCenteredKernel v (mpInversePolynomial γ L)‖^(2*q)
      ∂gaussianSample d m) ≤
      (d : ℝ)*(schurRandomCenteredInverseRadius*(q : ℝ)^2*
        (d : ℝ)^(-1/2 : ℝ))^(2*q) :=by
  have htrace :=abs_integral_schurRandomCenteredInverse_even_trace_le
    d m q L hq hd hm hcal hγ hγ1 hsmall
  have hn :=integral_schurRandomCenteredKernel_norm_even_le_trace
    (d:=d) (m:=m) (mpInversePolynomial γ L) hq
  have h2 : (2 : ℝ)≤(2 : ℝ)^(2*q) :=by
    calc
      _ =(2 : ℝ)^1 :=by ring
      _ ≤_ :=pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : ((2*q : ℕ) : ℝ)^2=4*(q : ℝ)^2 :=by push_cast;ring
  have hr : (2 : ℝ)^6715*((2*q : ℕ) : ℝ)^2=
      (2 : ℝ)^6717*(q : ℝ)^2 :=by
    rw [hsq,show (2 : ℝ)^6717=(2 : ℝ)^6715*4 by
      rw [congrArg (fun n : ℕ => (2 : ℝ)^n) (show 6717 = 6715+2 by norm_num), pow_add,
        show (2 : ℝ)^2=4 by norm_num]]
    ring
  have hdouble : 2*((2 : ℝ)^6717*(q : ℝ)^2)^(2*q)≤
      (schurRandomCenteredInverseRadius*(q : ℝ)^2)^(2*q) :=by
    calc
      _ ≤(2 : ℝ)^(2*q)*((2 : ℝ)^6717*(q : ℝ)^2)^(2*q) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ =(2*((2 : ℝ)^6717*(q : ℝ)^2))^(2*q) :=(mul_pow _ _ _).symm
      _ =_ :=by
        refine congrArg (· ^ (2*q)) ?_
        unfold schurRandomCenteredInverseRadius
        rw [show (2 : ℝ)^6718=2*(2 : ℝ)^6717 by
          rw [congrArg (fun n : ℕ => (2 : ℝ)^n) (show 6718 = 6717+1 by norm_num), pow_succ]; ring]
        ring
  calc
    _ ≤2*(d : ℝ)^((1 : ℤ)-(q : ℤ))*
        ((2 : ℝ)^6715*((2*q : ℕ) : ℝ)^2)^(2*q) :=hn.trans ((le_abs_self _).trans htrace)
    _ =(d : ℝ)^((1 : ℤ)-(q : ℤ))*
        (2*((2 : ℝ)^6717*(q : ℝ)^2)^(2*q)) :=by rw [hr];ring
    _ ≤(d : ℝ)^((1 : ℤ)-(q : ℤ))*
        (schurRandomCenteredInverseRadius*(q : ℝ)^2)^(2*q) :=
      mul_le_mul_of_nonneg_left hdouble (zpow_nonneg (Nat.cast_nonneg d) _)
    _ =_ :=by
      rw [schurRandomCentered_dimension_scale d q (by omega),mul_pow]
      ring

theorem eventually_schurRandomCenteredInverse_norm_moment
    (ε κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv L : ℕ,
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      L ≤ mpLongInverseCap κ d N →
      ∀m : ℕ,∀γ : ℝ,0 < m →2*((m : ℝ)/(d : ℝ)^2)=γ →1/4≤γ →γ≤3/4 →
      (∫v : Fin m→ Fin d→ℝ,
        ‖schurRandomCenteredKernel v (mpInversePolynomial γ L)‖^(2*sharpenedTraceOrder ε d)
          ∂gaussianSample d m) ≤
        (d : ℝ)*(schurRandomCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*
          (d : ℝ)^(-1/2 : ℝ))^(2*sharpenedTraceOrder ε d) :=by
  filter_upwards [eventually_endpointTerminalPool_ratio_small 419 ε κ hκ,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (2000 : ℕ)]
    with d hs hq hd N Dv L hbudget hL m γ hm hcal hγ hγ1
  apply integral_schurRandomCenteredInverse_norm_even_le d m
    (sharpenedTraceOrder ε d) L hq.2.1 hd hm hcal hγ hγ1
  have hE : 4*(2*sharpenedTraceOrder ε d)*(L+1)≤
      8*sharpenedTraceOrder ε d*(mpLongInverseCap κ d N+1) :=by
    calc
      _ =8*sharpenedTraceOrder ε d*(L+1) :=by ring
      _ ≤_ :=Nat.mul_le_mul_left _ (Nat.add_le_add_right hL 1)
  have hb : ((Dv+3*N+7 : ℕ) : ℝ)≤ Real.log (d : ℝ) :=hbudget
  have hh :=hs N Dv _ hb hE
  simpa only [show 412*419+40=172668 by decide] using hh

/-- A genuine operator failure estimate for the random-centered kernel.
This consumes one eighth of the inverse-square failure budget. -/
theorem eventually_schurRandomCenteredInverse_failure_le
    (ε κ : ℝ) (hκ : 0≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ N Dv L : ℕ,
      (rawVertexBudget N Dv : ℝ)≤ Real.log (d : ℝ) →
      L ≤ mpLongInverseCap κ d N →
      ∀m : ℕ,∀γ : ℝ,0 < m →2*((m : ℝ)/(d : ℝ)^2)=γ →1/4≤γ →γ≤3/4 →
      gaussianSample d m {v |¬QFBound (schurRandomCenteredKernel v (mpInversePolynomial γ L))
        ((4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
          (d : ℝ)^(-1/2 : ℝ))}≤ ENNReal.ofReal (1/(8*(d : ℝ)^2)) :=by
  filter_upwards [eventually_schurRandomCenteredInverse_norm_moment ε κ hκ,
    HorizontalSourceMoments.eventually_sharpened_source_Markov_ratio ε,
    eventually_sharpenedTraceOrder ε]
    with d hs hr hq N Dv L hbudget hL m γ hm hcal hγ hγ1
  have hp :=HorizontalSourceMoments.qfBound_failure_le_quarter_moment_radius
    (fun v : Fin m→ Fin d→ℝ=>schurRandomCenteredKernel v (mpInversePolynomial γ L))
    (schurRandomCenteredKernel_isPolyFn (mpInversePolynomial γ L))
    (schurRandomCenteredKernel_isSymm (mpInversePolynomial γ L))
    (show 0 < 2*sharpenedTraceOrder ε d by have hh:=hq.2.1;omega)
    (show 0 ≤ schurRandomCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*
      (d : ℝ)^(-1/2 : ℝ) by
      exact mul_nonneg (mul_nonneg schurRandomCenteredInverseRadius_pos.le (sq_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg d) _))
    (hs N Dv L hbudget hL m γ hm hcal hγ hγ1)
  have hscale : 4*(schurRandomCenteredInverseRadius*(sharpenedTraceOrder ε d : ℝ)^2*
      (d : ℝ)^(-1/2 : ℝ))=
      (4*schurRandomCenteredInverseRadius)*(sharpenedTraceOrder ε d : ℝ)^2*
        (d : ℝ)^(-1/2 : ℝ) :=by ring
  simpa only [hscale] using hp.trans (ENNReal.ofReal_le_ofReal hr)

end EllipsoidFitting.Graph.CompressedLiftGram

end
