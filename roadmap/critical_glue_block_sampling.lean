import graph.mp.orthogonal_window_criterion
import quantitative.localized_positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Critical glue block sampling

This module collects the following parts, each in its own section:

- `collision_propagators`: Signed propagation at every collision location
- `collision_propagator_decay`: Uniform inverse-order decay for the signed collision propagators
- `critical_edge_extension`: Degree-independent extension across the critical spectral edge
- `critical_fluctuation_repeat_count`: Exponential counting for repeated row labels
- `critical_glue_block_average`: From block tails to the tail of a reconstructed signed field
- `critical_glue_block_sampling`: Sampling the two endpoint columns without sampling internal columns
-/

/-! ## `collision_propagators` -/

section

/-! # Signed propagation at every collision location

For fixed spectral input, the propagation coefficients are the semicircle
expansion of the divided difference of the nonlinear activation. Its derivative
has absolute value at most one on the semicircle support.
-/

open Polynomial MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Roadmap
open Quantitative Graph.MPInverse Graph.MPDividedDifference

/-- The scalar polynomial multiplying the collision at level `s` once the sum
over activation modes has been taken. -/
noncomputable def collisionPropagator (K s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Ico (s+1) (12*K+2+1), C (activationCoefficients K j) *
    varianceChebyshev 1 (j-1-s)

/-- Removing the linear mode leaves derivative in `[-1,1]`. -/
noncomputable def nonlinearActivation (K : ℕ) : ℝ[X] := positiveLocalizedActivation K-X

private theorem variance_difference (x : ℝ) (n : ℕ) :
    differenceAt x (varianceChebyshev 1 (n+1)) =
      ∑ i ∈ Finset.range (n+1), C ((varianceChebyshev 1 i).eval x)*varianceChebyshev 1 (n-i) := by
  apply differenceAt_unique
  apply Polynomial.funext
  intro y
  have h := congrArg (Polynomial.eval (y+2)) (differenceAt_mul_identity (x+2) (mpOrthogonal 1 (n+1)))
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    mpOrthogonal_difference_eval_convolution] at h
  have H (a : ℝ) (j : ℕ) : (mpOrthogonal 1 j).eval (a+2) = (varianceChebyshev 1 j).eval a := by
    simp only [mpOrthogonal,eval_comp,eval_sub,eval_X,eval_C]
    congr 1; ring
  simpa only [H,add_sub_add_right_eq_sub,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_finsetSum] using h

private noncomputable def modeCoeff (s : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := chebCoeff (fun x => p.eval x) s
  map_add' p q := chebCoeff_polynomial_add p q s
  map_smul' c p := chebCoeff_polynomial_smul c p s

private theorem unitMode_eval (s : ℕ) (x : ℝ) :
    (varianceChebyshev 1 s).eval x = (Chebyshev.U ℝ s).eval (x/2) := by
  rw [varianceChebyshev_eval 1 (by norm_num)]
  simp

private theorem modeCoeff_unitMode (s j : ℕ) :
    modeCoeff s (varianceChebyshev 1 j) = if j=s then 1 else 0 := by
  change (∫ x, (varianceChebyshev 1 j).eval x * _ * semicircleDensity x) = _
  simp only [unitMode_eval]
  exact integral_chebyshevU_mul_chebyshevU j s

private theorem modeCoeff_difference (x : ℝ) (s j : ℕ) :
    modeCoeff s (differenceAt x (varianceChebyshev 1 j)) =
    if s< j then (varianceChebyshev 1 (j-1-s)).eval x else 0 := by
  cases j with
  | zero => rw [varianceChebyshev_zero,← Polynomial.C_1,differenceAt_C,map_zero]; simp
  | succ n =>
    rw [variance_difference,map_sum]
    simp only [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,modeCoeff_unitMode,
      Nat.add_sub_cancel]
    by_cases hs : s≤ n
    · rw [ite_eq_left (by omega),Finset.sum_eq_single (n-s)]
      · rw [ite_eq_left (by omega),mul_one]
      · intro i hi hne
        have := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega),mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega),mul_zero]

private theorem polynomial_expansion (p : ℝ[X]) (D : ℕ) (h : p.natDegree ≤ D) :
    p = ∑ j ∈ Finset.range (D+1), (modeCoeff j p) • varianceChebyshev 1 j := by
  apply Polynomial.funext
  intro x
  simpa only [modeCoeff, LinearMap.coe_mk, AddHom.coe_mk,chebProjection,eval_finsetSum,
    eval_smul,smul_eq_mul,unitMode_eval] using congrFun (polynomial_eq_chebProjection p D h) x

private theorem modeCoeff_nonlinear (K j : ℕ) :
    modeCoeff j (nonlinearActivation K) = activationCoefficients K j := by
  rw [nonlinearActivation,map_sub,show (X:ℝ[X])=varianceChebyshev 1 1 by simp,modeCoeff_unitMode]
  by_cases hj : j=1
  · subst j
    change chebCoeff _ 1 - (if (1:ℕ)=1 then 1 else 0) = _
    rw [positiveLocalizedActivation_chebCoeff_one,activationCoefficients_one]; norm_num
  · simp only [ite_eq_right (Ne.symm hj),sub_zero, activationCoefficients,ite_eq_right hj]
    rfl

/-- Each location is a genuine semicircle coefficient of one divided difference,
with the repeated-node value included. -/
theorem collisionPropagator_eval_eq_coeff (K s : ℕ) (x : ℝ) :
    (collisionPropagator K s).eval x =
      chebCoeff (fun y => (differenceAt x (nonlinearActivation K)).eval y) s := by
  let p := nonlinearActivation K
  have hdeg : p.natDegree ≤ 12*K+2 := (natDegree_sub_le _ _).trans
    (max_le (positiveLocalizedActivation_natDegree_le _) (by simp))
  change _ = modeCoeff s (differenceAt x p)
  conv_rhs => rw [polynomial_expansion p _ hdeg]
  simp only [map_sum,map_smul,smul_eq_mul,modeCoeff_difference,p,modeCoeff_nonlinear]
  have hsets : (Finset.range (12*K+2+1)).filter (s<·) = Finset.Ico (s+1) (12*K+2+1) := by
    ext i; simp; omega
  rw [collisionPropagator, eval_finsetSum,← hsets, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem nonlinearActivation_derivative_bound (K : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    |(nonlinearActivation K).derivative.eval x| ≤ 1 := by
  have he := ((localizedActivation K).hasDerivAt x).unique (localizedActivation_hasDerivAt K x)
  simp only [nonlinearActivation,positiveLocalizedActivation,derivative_sub,derivative_add,
    derivative_C,derivative_X,add_zero,eval_sub,eval_one,he]
  exact abs_le.mpr ⟨by linarith [localizedSlope_nonneg K hx.1],by linarith [localizedSlope_le_two K hx.2]⟩

theorem nonlinearActivation_difference_bound (K : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (-2:ℝ) 2) (hy : y ∈ Set.Icc (-2:ℝ) 2) :
    |(differenceAt x (nonlinearActivation K)).eval y| ≤ 1 := by
  by_cases hxy : y=x
  · rw [hxy,differenceAt_eval_self]; exact nonlinearActivation_derivative_bound K hx
  let p := nonlinearActivation K
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (p.hasDerivAt z).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using nonlinearActivation_derivative_bound K hz)
    (convex_Icc (-2:ℝ) 2) hx hy
  have h := congrArg (Polynomial.eval y) (differenceAt_mul_identity x p)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at h
  simp only [Real.norm_eq_abs,one_mul, ← h,abs_mul] at hb
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mp (hb.trans_eq (mul_one _).symm)

/-- The sum of squared location propagators is bounded by one, uniformly in
the degree, the number of locations, and the input in the semicircle support. -/
theorem collisionPropagator_sum_sq_le (K : ℕ) (S : Finset ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    ∑ s ∈ S, ((collisionPropagator K s).eval x)^2 ≤ 1 := by
  simp only [collisionPropagator_eval_eq_coeff]
  apply (sum_chebCoeff_sq_le_integral_sq (by fun_prop) S).trans
  exact (integral_sq_mul_semicircleDensity_le_of_abs_le (by fun_prop) zero_le_one
    (fun y hy => nonlinearActivation_difference_bound K hx hy)).trans_eq (by norm_num)

end EllipsoidFitting.Roadmap

end

/-! ## `collision_propagator_decay` -/

section

/-! # Uniform inverse-order decay for the signed collision propagators

The divided difference of the activation is increasing in its second argument.
Its total variation on the semicircle interval is at most two. Multiplying the
Chebyshev kernel by the semicircle density bounds its absolute value by
`1 / π`. The sparse derivative identity then bounds every location coefficient.
-/

open Polynomial Real MeasureTheory
open scoped Classical BigOperators

namespace EllipsoidFitting.Roadmap
open Quantitative Graph.MPDividedDifference

private theorem nonlinear_derivative_monotone (K : ℕ) :
    Monotone (fun t => (nonlinearActivation K).derivative.eval t) := by
  have hs (y : ℝ) : (nonlinearActivation K).derivative.eval y = (localizedSlope K).eval y-1 := by
    have he := ((localizedActivation K).hasDerivAt y).unique (localizedActivation_hasDerivAt K y)
    simp [nonlinearActivation,positiveLocalizedActivation,he]
  intro y z hyz
  dsimp only
  rw [hs,hs,sub_le_sub_iff_right,localizedSlope_eval,localizedSlope_eval]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (localizedKernelMass_pos K).le)
  have hc := (localizedKernel K).continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (-2) y) (hc.intervalIntegrable y z)
  linarith only [h,intervalIntegral.integral_nonneg_of_forall (μ:=volume) hyz (localizedKernel_nonneg K)]

private theorem difference_average (p : ℝ[X]) (x y : ℝ) :
    (differenceAt x p).eval y = ∫ t in (0:ℝ)..1, p.derivative.eval (x+t*(y-x)) := by
  by_cases hxy : y=x
  · subst y; simp [differenceAt_eval_self]
  have hd (t : ℝ) : HasDerivAt (fun t => x+t*(y-x)) (y-x) t := by
    simpa using (((hasDerivAt_id t).mul_const (y-x)).const_add x)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => (p.hasDerivAt _).comp t (hd t)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Function.comp_apply, zero_mul,add_zero,one_mul,add_sub_cancel,intervalIntegral.integral_mul_const] at H
  have he := congrArg (Polynomial.eval y) (differenceAt_mul_identity x p)
  simp only [eval_mul,eval_sub,eval_X,eval_C] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [mul_comm _ (y-x),he,H]

/-- The spectral divided difference is monotone in the integration variable,
also across the repeated node. -/
theorem nonlinearActivation_difference_monotone (K : ℕ) (x : ℝ) :
    Monotone (fun y => (differenceAt x (nonlinearActivation K)).eval y) := by
  intro y z h
  dsimp only
  rw [difference_average,difference_average]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  exact nonlinear_derivative_monotone K (by gcongr; exact ht.1)

/-- Multiplication by the semicircle density removes the endpoint singularity
of the second-kind Chebyshev polynomials uniformly in their order. -/
private theorem weighted_mode_abs (j : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (-2:ℝ) 2) :
    |(Chebyshev.U ℝ j).eval (y/2)*semicircleDensity y| ≤ 1/2 := by
  let θ := arccos (y/2)
  have hcos : cos θ = y/2 := cos_arccos (by linarith [hy.1]) (by linarith [hy.2])
  have he : 2*cos θ = y := by rw [hcos]; ring
  have hw := semicircleDensity_two_mul_cos (θ:=θ) (arccos_nonneg _) (arccos_le_pi _)
  change semicircleDensity (2*cos θ) = sin θ / π at hw
  rw [he] at hw
  rw [hw,←hcos,←mul_div_assoc,Chebyshev.U_real_cos,abs_div,abs_of_pos pi_pos]
  exact (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.pi_gt_three]))

private theorem derivative_mode_le_one (Q : ℝ[X]) (hmono : Monotone (fun y => Q.eval y))
    (hq : ∀ y ∈ Set.Icc (-2:ℝ) 2, |Q.eval y| ≤ 1) (j : ℕ) :
    |chebCoeff (fun y => Q.derivative.eval y) j| ≤ 1 := by
  have hρ := continuous_semicircleDensity
  have hd (t : ℝ) : 0 ≤ Q.derivative.eval t := (Q.hasDerivAt t).nonneg_of_monotone hmono
  unfold chebCoeff
  rw [integral_mul_semicircleDensity_eq_intervalIntegral]
  apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-2:ℝ) ≤ 2)).trans
  calc
    _ ≤ ∫ y in (-2:ℝ)..2, Q.derivative.eval y * (1/2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro y hy
      rw [mul_assoc,abs_mul,abs_of_nonneg (hd y)]
      exact mul_le_mul_of_nonneg_left (weighted_mode_abs j hy) (hd y)
    _ = (Q.eval 2-Q.eval (-2))*(1/2) := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Q.hasDerivAt t)
          (Q.derivative.continuous.intervalIntegrable _ _)]
    _ ≤ 1 := by linarith only [(abs_le.mp (hq 2 (by norm_num))).2,
                                 (abs_le.mp (hq (-2) (by norm_num))).1]

/-- A uniform inverse-order bound for each signed location propagator. -/
theorem collisionPropagator_decay (K s : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    |(collisionPropagator K s).eval x| ≤ 4 / ((s:ℝ)+1) := by
  let Q := differenceAt x (nonlinearActivation K)
  have hb := derivative_mode_le_one Q (nonlinearActivation_difference_monotone K x)
    (fun _ => nonlinearActivation_difference_bound K hx)
  have h0 := collisionPropagator_sum_sq_le K {s} hx
  simp only [Finset.sum_singleton] at h0
  have h1 := (sq_le_one_iff_abs_le_one _).mp h0
  rcases s with _ | _ | n
  · norm_num; linarith
  · norm_num; linarith
  rw [collisionPropagator_eval_eq_coeff]
  change |chebCoeff (fun y => Q.eval y) (n+2)| ≤ _
  rw [chebCoeff_derivative_relation]
  apply (abs_sub _ _).trans
  push_cast
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+2),
    abs_of_pos (by positivity : 0<(n:ℝ)+4)]
  calc
    _ ≤ 1/((n:ℝ)+2) + 1/((n:ℝ)+2) := by
      exact add_le_add (div_le_div_of_nonneg_right (hb _) (by positivity))
        ((div_le_div_of_nonneg_right (hb _) (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith)))
    _ ≤ _ := by
      rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) n]

end EllipsoidFitting.Roadmap

end

/-! ## `critical_edge_extension` -/

section

/-! # Degree-independent extension across the critical spectral edge

The Chebyshev extremal property extends an interval bound to a strip of
width inverse degree squared at a fixed multiplicative cost. It applies
to polynomials with signed coefficients, including collision propagators.
-/
open Polynomial
namespace EllipsoidFitting.Roadmap
open Quantitative

private theorem chebyshevT_outer {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    (Chebyshev.T ℝ n).eval x ≤ chebRatio x ^ n := by
  let u := Real.arcosh x
  have hu := Real.arcosh_nonneg hx
  have he : Real.exp u = chebRatio x := Real.exp_arcosh hx
  have hc : Real.cosh u = x := Real.cosh_arcosh hx
  rw [←hc, Chebyshev.T_real_cosh, hc, ←he, ←Real.exp_nat_mul]
  simp only [Int.cast_natCast]
  rw [Real.cosh_eq]
  have hh : -((n:ℝ)*u) ≤ n*u := by have : 0 ≤ (n:ℝ)*u := mul_nonneg (Nat.cast_nonneg n) hu; linarith
  linarith only [Real.exp_le_exp.mpr hh]

/-- The extension factor is at most exp(2S) when N√τ ≤ S. -/
theorem polynomial_bound_critical_edge_of_scale (p : ℝ[X]) (N : ℕ) (hdegree : p.natDegree ≤ N)
    {B τ S : ℝ} (hS : 0 ≤ S) (hB : 0 < B) (hτ : 0 ≤ τ) (hu : τ ≤ 1) (hN : (N:ℝ)*Real.sqrt τ ≤ S)
    (hbound : ∀ x, |x| ≤ 2 → |p.eval x| ≤ B) {x : ℝ} (hx : |x| ≤ 2+τ) :
    |p.eval x| ≤ B*Real.exp (2*S) := by
  have he : 1 ≤ Real.exp (2*S) := Real.one_le_exp (by positivity)
  by_cases hin : |x| ≤ 2
  · exact (hbound _ hin).trans (le_mul_of_one_le_right hB.le he)
  let y := |x|/2
  let a : ℝ := if 0 ≤ x then 2 else -2
  have ha : |a| = 2 := by dsimp [a]; split <;> norm_num
  have hxy : a*y = x := by
    dsimp [a,y]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hy : 1 ≤ y := by dsimp [y]; push Not at hin; linarith
  have hyr : y ≤ 1+τ/2 := by dsimp [y]; linarith
  let P := C B⁻¹ * p.comp (C a * X)
  have hdeg : P.natDegree ≤ N := by
    apply (natDegree_C_mul_le ..).trans
    apply natDegree_comp_le.trans
    simpa using Nat.mul_le_mul hdegree (natDegree_C_mul_le a (X : ℝ[X]))
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |P.eval t| ≤ 1 := by
    have hab : |a*t| ≤ 2 := by rw [abs_mul,ha]; linarith only [(abs_le.mpr ht : |t| ≤ 1)]
    simp only [P,eval_mul,eval_C,eval_comp,eval_X,abs_mul,abs_inv,abs_of_pos hB]
    exact (inv_mul_le_iff₀ hB).mpr (by simpa using hbound _ hab)
  have hnorm (Q : ℝ[X]) (hQ : Q.natDegree ≤ N)
      (hbQ : ∀ t ∈ Set.Icc (-1:ℝ) 1, |Q.eval t| ≤ 1) :
      Q.eval y ≤ (Chebyshev.T ℝ N).eval y := by
    simpa using Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=0) hy
      (degree_le_of_natDegree_le hQ) hbQ
  have hp : |P.eval y| ≤ (Chebyshev.T ℝ N).eval y := abs_le.mpr ⟨by
    have hh := hnorm (-P) (by simpa using hdeg) (fun t ht => by simpa using hb t ht)
    simpa only [eval_neg,neg_le] using hh, hnorm P hdeg hb⟩
  have hr := (chebyshevT_outer hy N).trans (pow_le_pow_left₀
    (zero_le_one.trans (one_le_chebRatio hy)) (chebRatio_monotoneOn hy (show 1 ≤ 1+τ/2 by linarith) hyr) N)
  have htail := (hp.trans hr).trans ((chebRatio_edge_pow_le_exp hτ hu N).trans
    (Real.exp_le_exp.mpr (show 2*(N:ℝ)*Real.sqrt τ ≤ 2*S by linarith only [hN])))
  simp only [P,eval_mul,eval_C,eval_comp,eval_X,hxy,abs_mul,abs_inv,abs_of_pos hB] at htail
  exact (inv_mul_le_iff₀ hB).mp htail

end EllipsoidFitting.Roadmap

end

/-! ## `critical_fluctuation_repeat_count` -/

section

/-! # Exponential counting for repeated row labels

For maps of `N` slots into `m` rows, a new slot has at most `N` choices
that reuse a row. Applying this once per slot bounds the generating function
for the number of hits in the rows already used. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.RepeatCount

/-- Number of occurrences beyond the first occurrence of each value. -/
noncomputable def mapHits {N m : ℕ} (w : Fin N → Fin m) : ℕ :=
  N - (Finset.univ.image w).card

private theorem image_cons {N m : ℕ} (x : Fin m) (w : Fin N → Fin m) :
    Finset.univ.image (Fin.cons x w) = insert x (Finset.univ.image w) := by
  ext z
  simp [Fin.exists_fin_succ, eq_comm]

private theorem hits_cons {N m : ℕ} (x : Fin m) (w : Fin N → Fin m) :
    mapHits (Fin.cons x w) = mapHits w + if x ∈ Finset.univ.image w then 1 else 0 := by
  have hb : (Finset.univ.image w).card ≤ N := (Finset.card_image_le).trans_eq (by simp)
  unfold mapHits
  rw [image_cons]
  by_cases hx : x ∈ Finset.univ.image w
  · simp [hx]; omega
  · simp [hx]

/-- An exponential moment bound for all row maps, with arbitrary repeated
entries allowed. -/
theorem sum_mapHits_le (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (N : ℕ) :
    (∑ w : Fin N → Fin m, z^mapHits w) ≤ ((m:ℝ)+N*z)^N := by
  induction N with
  | zero => simp [mapHits]
  | succ n ih =>
    let A := (m:ℝ)+n*z
    have hinner (w : Fin n → Fin m) : (∑ x, z^mapHits (Fin.cons x w)) ≤ A*z^mapHits w := by
      let U := Finset.univ.image w
      have hU : (U.card:ℝ) ≤ n := by
        exact_mod_cast (show U.card ≤ n from Finset.card_image_le.trans_eq (by simp))
      have hstep (x : Fin m) : z^mapHits (Fin.cons x w) ≤
          z^mapHits w + (if x∈U then z*z^mapHits w else 0) := by
        rw [hits_cons]
        change z^(mapHits w + if x∈U then 1 else 0) ≤ _
        split_ifs
        · simp [pow_succ,mul_comm]; positivity
        · simp
      apply (Finset.sum_le_sum (fun x _ => hstep x)).trans
      rw [Finset.sum_add_distrib, ←Finset.sum_filter]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Finset.filter_mem_eq_inter,Finset.univ_inter]
      dsimp only [A]
      nlinarith only [mul_le_mul_of_nonneg_right hU (mul_nonneg hz (pow_nonneg hz (mapHits w)))]
    calc
      _ = ∑ w : Fin n → Fin m, ∑ x, z^mapHits (Fin.cons x w) := by
        rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)), Fintype.sum_prod_type]
        exact Finset.sum_comm
      _ ≤ ∑ w : Fin n → Fin m, A*z^mapHits w := Finset.sum_le_sum (fun w _ => hinner w)
      _ ≤ A*A^n := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ih (by dsimp [A]; positivity)
      _ = A^(n+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by dsimp [A]; positivity)
        dsimp only [A]
        push_cast
        linarith

/-- Weight of all row maps with at least `q` repeated slots in the sparse
regime. The argument only uses the first `q` forced hits in the tilt. -/
theorem weighted_map_hits_le {N m q : ℕ} (hN : 0 < N) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (hsparse : B*(N:ℝ)^2 ≤ m) :
    (∑ w : Fin N → Fin m, if q ≤ mapHits w then B^mapHits w else 0) ≤
      (m:ℝ)^N * Real.exp 1 * (B*(N:ℝ)^2/m)^q := by
  let z := (m:ℝ)/(N:ℝ)^2
  let r := B*(N:ℝ)^2/m
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hz : 0 < z := by dsimp [z]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one hmr).mpr hsparse
  have heq : B = r*z := by dsimp [r,z]; field_simp
  have hmg : ((m:ℝ)+N*z)^N ≤ (m:ℝ)^N*Real.exp 1 := by
    have hx : (m:ℝ)+N*z = m*(1+1/(N:ℝ)) := by dsimp [z]; field_simp
    rw [hx,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hmr.le _)
    have he : (1+1/(N:ℝ))^N ≤ (Real.exp (1/(N:ℝ)))^N :=
      pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (1/(N:ℝ))]) _
    apply he.trans_eq
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  calc
    _ ≤ ∑ w : Fin N → Fin m, r^q*z^mapHits w := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs with hw
      · rw [heq,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hw) (pow_nonneg hz.le _)
      · positivity
    _ ≤ r^q*((m:ℝ)^N*Real.exp 1) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_mapHits_le m hz.le N).trans hmg) (pow_nonneg hr q)
    _ = _ := mul_comm _ _

/-- Repeated row labels across the tuple of row injections. -/
noncomputable def hits {n a m : ℕ} (s : Fin n → (Fin a ↪ Fin m)) : ℕ :=
  n*a - (Finset.univ.image (fun z : Fin n × Fin a => s z.1 z.2)).card

/-- Every replica uses a row that another replica also uses. -/
def NoIsolated {n a m : ℕ} (s : Fin n → (Fin a ↪ Fin m)) : Prop :=
  ∀ j, ∃ k, k ≠ j ∧ ∃ r u, s j r = s k u

/-- Each repeated occurrence can account for at most two replicas in the
no-isolation condition. This charges multiple uses of one row only once
for each occurrence after its first. -/
theorem noIsolated_le_twice_hits {n a m : ℕ} {s : Fin n → (Fin a ↪ Fin m)}
    (h : NoIsolated s) : n ≤ 2*hits s := by
  let F (z : Fin n × Fin a) := s z.1 z.2
  let I := Finset.univ.image F
  let fiber (v : Fin m) := Finset.univ.filter (fun z => F z = v)
  let M := I.filter (fun v => 1 < (fiber v).card)
  let U := Finset.univ.filter (fun z => F z ∈ M)
  have hU : (∑ v ∈ M, (fiber v).card) = U.card :=
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ M F
  have hI : n*a = ∑ v ∈ I, (fiber v).card := by
    simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
      Finset.card_eq_sum_card_image F Finset.univ
  have hcover : n ≤ U.card := by
    choose k hk r u he using h
    let pick (j : Fin n) : Fin n × Fin a := (j,r j)
    have hinj : Function.Injective pick := fun _ _ hp => congrArg Prod.fst hp
    have hsub : Finset.univ.image pick ⊆ U := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      have hmem : 1 < (fiber (F (pick j))).card := by
        apply Finset.one_lt_card.mpr
        refine ⟨pick j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
          (k j,u j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he j).symm⟩,?_⟩
        intro heq
        exact hk j (congrArg Prod.fst heq).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),hmem⟩⟩
    simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card hsub
  have heach (v) (hv : v ∈ I) :
      2 + (if 1 < (fiber v).card then (fiber v).card else 0) ≤ 2*(fiber v).card := by
    have hpos : 0 < (fiber v).card := by
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hv
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    split_ifs <;> omega
  have hcard := Finset.sum_le_sum heach
  rw [Finset.sum_add_distrib, ←Finset.sum_filter, ←Finset.mul_sum,←hI,
    Finset.sum_const,nsmul_eq_mul] at hcard
  change I.card*2 + (∑ v ∈ M, (fiber v).card) ≤ 2*(n*a) at hcard
  rw [hU] at hcard
  change n ≤ 2*(n*a-I.card)
  omega

private def flatten {n a m : ℕ} (s : Fin n → (Fin a ↪ Fin m)) (i : Fin (n*a)) : Fin m :=
  s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem flatten_injective {n a m : ℕ} : Function.Injective (@flatten n a m) := by
  intro s t ht
  funext j
  apply DFunLike.ext
  intro i
  simpa only [flatten, Equiv.symm_apply_apply] using congrFun ht (finProdFinEquiv (j,i))

private theorem mapHits_flatten {n a m : ℕ} (s : Fin n → (Fin a ↪ Fin m)) :
    mapHits (flatten s) = hits s := by
  change n*a - (Finset.univ.image (flatten s)).card = n*a - (Finset.univ.image _).card
  congr 2
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨finProdFinEquiv.symm i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨finProdFinEquiv i,by simpa only [flatten,Equiv.symm_apply_apply] using hi⟩

/-- Weighted number of tuples of row injections in which all replicas collide
with another replica. The bound uses a factor `B` for every repeated row slot
and pays at least `q` independent row coincidences among `2q` replicas. -/
theorem weighted_noIsolated_le {n a m q : ℕ} (hn : n = 2*q) (hN : 0 < n*a) (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (hsparse : B*((n*a:ℕ):ℝ)^2 ≤ m) :
    (∑ s : Fin n → (Fin a ↪ Fin m), if NoIsolated s then B^hits s else 0) ≤
      (m:ℝ)^(n*a) * Real.exp 1 * (B*((n*a:ℕ):ℝ)^2/m)^q := by
  let W (w : Fin (n*a) → Fin m) := if q ≤ mapHits w then B^mapHits w else 0
  have hnon (w) : 0 ≤ W w := by dsimp [W]; split_ifs <;> positivity
  calc
    _ ≤ ∑ s : Fin n → (Fin a ↪ Fin m), W (flatten s) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : NoIsolated s
      · have hhit := noIsolated_le_twice_hits hs
        have hq : q ≤ hits s := by omega
        simp [W,hs,mapHits_flatten,hq]
      · simpa only [hs,ite_false] using hnon (flatten s)
    _ = ∑ w ∈ Finset.univ.image (@flatten n a m), W w := by
      rw [Finset.sum_image (fun _ _ _ _ h => flatten_injective h)]
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ => hnon w)
    _ ≤ _ := weighted_map_hits_le hN hm hB hsparse

end EllipsoidFitting.Roadmap.RepeatCount

end

/-! ## `critical_glue_block_average` -/

section

/-! # From block tails to the tail of a reconstructed signed field

The estimate uses the average probability and squared size of a block.
Its exceptional probability is independent of the number of candidate
blocks, which can be exponential in the ambient dimension. -/

open Filter MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation

/-- Suppose c times the target norm is bounded by the sum of the block
norms. An L² bound on each block controls its contribution on the event
where its individual operator estimate fails. -/
theorem reconstructed_block_tail {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset I) (hS : S.Nonempty) (X : Ω → ℝ) (Y Q : I → Ω → ℝ)
    {c r u E p : ℝ} (hc : 0< c) (hr : 0< r) (hu : 0< u) (hp : 0≤ p)
    (hrec : ∀ x,c*X x ≤ ∑ i∈S,Y i x)
    (hsize : ∀ i∈S,∀ x,(Y i x)^2≤ Q i x) (hI : ∀ i∈S,Integrable (Q i) μ)
    (hE : ∀ i∈S,(∫ x,Q i x ∂μ)≤ E) (hmeas : ∀ i∈S,MeasurableSet {x | r< Y i x})
    (hbad : ∀ i∈S,μ {x | r< Y i x} ≤ ENNReal.ofReal p) :
    μ {x | 2*(S.card:ℝ)*r/c< X x} ≤ ENNReal.ofReal ((E/u+u*p)/r) := by
  let A i := {x | r< Y i x}
  let F i := fun x => Q i x/u + (A i).indicator (fun _ => u) x
  have hn : (0:ℝ)< S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hFi i (hi : i∈S) : Integrable (F i) μ :=
    ((hI i hi).div_const _).add ((integrable_const u).indicator (hmeas i hi))
  have hF0 i (hi : i∈S) x : 0≤ F i x := add_nonneg
    (div_nonneg ((sq_nonneg _).trans (hsize i hi x)) hu.le) (Set.indicator_nonneg (fun _ _ => hu.le) _)
  have hbound i (hi : i∈S) x : Y i x≤ r+F i x := by
    by_cases h : x∈A i
    · simp only [F,Set.indicator_of_mem h]
      have hh := hsize i hi x
      have ht : u*Y i x≤ Q i x+u^2 := by nlinarith only [sq_nonneg (Y i x-u/2),hh,sq_nonneg u]
      have ht' : Y i x*u≤ Q i x+u*u := by linarith only [ht]
      have := (le_div_iff₀ hu).mpr ht'
      rw [add_div,mul_div_cancel_right₀ _ hu.ne'] at this
      linarith
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_right (hF0 i hi x))
  have hprice i (hi : i∈S) : (∫ x,F i x ∂μ)≤ E/u+u*p := by
    dsimp only [F]
    rw [integral_add ((hI i hi).div_const _) ((integrable_const u).indicator (hmeas i hi)),integral_div,
      integral_indicator_const u (hmeas i hi),smul_eq_mul]
    have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbad i hi)
    rw [ENNReal.toReal_ofReal hp] at hp'
    exact add_le_add (div_le_div_of_nonneg_right (hE i hi) hu.le)
      ((mul_le_mul_of_nonneg_right hp' hu.le).trans_eq (mul_comm _ _))
  let G := fun x => ∑ i∈S,F i x
  have hm := ((integrable_finsetSum S hFi).div_const ((S.card:ℝ)*r)).measure_le_integral
    (ae_of_all _ (fun x => div_nonneg (Finset.sum_nonneg (fun i hi => hF0 i hi x)) (by positivity)))
    (s:={x | 2*(S.card:ℝ)*r/c< X x}) (fun x (hx : 2*(S.card:ℝ)*r/c< X x) => by
      apply (le_div_iff₀ (mul_pos hn hr)).mpr
      have hq := (hrec x).trans (Finset.sum_le_sum (fun i hi => hbound i hi x))
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hq
      have hx' := (div_lt_iff₀ hc).mp hx
      linarith)
  apply hm.trans
  rw [integral_div,integral_finsetSum S hFi]
  apply ENNReal.ofReal_le_ofReal
  have hsum := Finset.sum_le_sum (fun i hi => hprice i hi)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  exact (div_le_div_of_nonneg_right hsum (by positivity : 0≤(S.card:ℝ)*r)).trans_eq (by field_simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_block_sampling` -/

section

/-! # Sampling the two endpoint columns without sampling internal columns

The chance that a fixed-size block avoids the internal columns, conditional
on containing both endpoints, is at least one half when the expected number
of exposed internal columns is at most one half. -/

namespace EllipsoidFitting.Roadmap.FirstFluctuation

private theorem choose_with_bad (a r k : ℕ) :
    (a+r).choose (k+1) ≤ a.choose (k+1)+r*((a+r)-1).choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.mul_le_mul_left r (Nat.choose_le_choose k (Nat.sub_le (a+r) 1))
    rw [Nat.add_succ,Nat.choose_succ_succ,Nat.succ_sub_one,Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    omega

private theorem choose_avoiding_half (n r k : ℕ) (hr : r≤ n) (h : 2*r*k≤ n) :
    n.choose k ≤ 2*(n-r).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ n =>
      have hd := choose_with_bad (n+1-r) r k
      rw [Nat.sub_add_cancel hr,Nat.add_sub_cancel] at hd
      have he := Nat.add_one_mul_choose_eq n k
      have hc : 2*(n+1)*(r*n.choose k) ≤ (n+1)*(n+1).choose (k+1) := by
        calc _ = (2*r*(k+1))*(n+1).choose (k+1) := by
                   linear_combination 2*r*he
             _ ≤ _ := Nat.mul_le_mul_right _ h
      apply Nat.le_of_mul_le_mul_left (c:=n+1) _ (by omega)
      nlinarith only [hc,Nat.mul_le_mul_left (2*(n+1)) hd]

/-- Ratio bound between the number of all blocks and the exact clean-block
multiplicity. It loses at most twice the reciprocal endpoint probability. -/
theorem clean_glue_block_sampling (d R l : ℕ) (hR : 1≤ R) (hfit : 2*R≤ d) (hl : 2≤ l)
    (hroom : 2*(2*R-2)*(l-2)≤ d-2) :
    l*(l-1)*d.choose l ≤ 2*d*(d-1)*(d-2*R).choose (l-2) := by
  obtain ⟨n,hn⟩ : ∃ n,d=n+2 := ⟨d-2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k,l=k+2 := ⟨l-2,by omega⟩
  subst d l
  simp only [Nat.add_sub_cancel] at hroom ⊢
  have hg := choose_avoiding_half n (2*R-2) k (by omega) hroom
  rw [show n-(2*R-2)=n+2-2*R by omega] at hg
  calc _ = (n+2)*(n+1)*n.choose k := by
             have h₁ := Nat.add_one_mul_choose_eq (n+1) (k+1)
             have h₂ := Nat.add_one_mul_choose_eq n k
             simp only [show k+2-1=k+1 by omega]
             symm
             linear_combination (k+1)*h₁+(n+2)*h₂
       _ ≤ _ := (Nat.mul_le_mul_left ((n+2)*(n+1)) hg).trans_eq (by
          simp only [show n+2-1=n+1 by omega]
          ring)

/-- Reserve about one column in every four times the total cost. The global
operator-norm estimate then costs at most a quadratic polynomial in that cost. -/
def glueBlockSize (d R : ℕ) := (d-2)/(4*R)+2

theorem clean_glue_sampling_loss (d R : ℕ) (hR : 1≤ R) (hfit : 2*R≤ d) :
    d.choose (glueBlockSize d R) ≤ 32*R^2*(d-2*R).choose (glueBlockSize d R-2) := by
  let k := (d-2)/(4*R)
  have hl : glueBlockSize d R=k+2 := rfl
  have hlow : 4*R*k≤ d-2 := Nat.mul_div_le (d-2) (4*R)
  have hhi : d-2<4*R*(k+1) := Nat.lt_mul_div_succ (d-2) (by omega : 0<4*R)
  have hbad : 2*(2*R-2)*k≤ d-2 := (Nat.mul_le_mul_right k (by omega)).trans hlow
  have hc := clean_glue_block_sampling d R (k+2) hR hfit (Nat.le_add_left 2 k) (by simpa using hbad)
  have hd : d≤4*R*(k+2) := by nlinarith only [hhi,Nat.sub_add_cancel (by omega : 2≤ d),hR]
  have hd' : d-1≤4*R*(k+1) := by omega
  have hprod := Nat.mul_le_mul hd hd'
  have hp : 2*d*(d-1) ≤ (k+2)*(k+1)*(32*R^2) := by nlinarith only [hprod]
  rw [hl]
  apply Nat.le_of_mul_le_mul_left (c:=(k+2)*(k+1)) _ (by positivity)
  calc _ ≤ _ := hc
       _ ≤ _ := Nat.mul_le_mul_right _ hp
       _ = _ := by ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end
