import graph.semicircle.coarse_moment_transfer
import graph.ideal.trace_decomposition
import graph.scalar.nonideal_trace
import graph.projection_obstruction
import graph.weighted.offdiag_measurement_response
import graph.centered.semicircle_trace_copies

/-!
# Convolution moment transfer

This module collects the following parts, each in its own section:

- `bias_assembly`: Actual arbitrary-arity semicircle mean estimate
- `convolution_moment_transfer`: Moment transfer through the complete actual collision convolution
-/

/-! ## `bias_assembly` -/

section

/-!
# Actual arbitrary-arity semicircle mean estimate

The exact ideal contribution has Catalan moments. Its finite-label depletion
and the complete positive-deficit contribution give uniform finite moment
errors. The proved analytic transfer then bounds the actual whole matrix bias.
-/

open MeasureTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion NonnegativeMoments NormalizedCoefficients

private theorem catalanSemicircleMoment_nonneg (k : ℕ) :
    0 ≤ catalanSemicircleMoment k := by
  unfold catalanSemicircleMoment
  split_ifs <;> positivity

private theorem catalanSemicircleMoment_le_two_pow (k : ℕ) :
    catalanSemicircleMoment k ≤ (2 : ℝ) ^ k := by
  rw [← unitSemicircleMoment_eq_catalan]
  apply integral_mul_semicircleDensity_le_of_le (by fun_prop)
  intro x hx
  have habs : |x| ≤ 2 := abs_le.mpr hx
  calc
    x ^ k ≤ |x ^ k| := le_abs_self _
    _ = |x| ^ k := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) habs k

private theorem squared_order_catalan_le_exp (k : ℕ) :
    (k : ℝ) ^ 2 * catalanSemicircleMoment k ≤
      Real.exp (10 * ((k : ℝ) + 1) ^ 2) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkexp : (k : ℝ) ≤ Real.exp (k : ℝ) := by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have hk2 : (k : ℝ) ^ 2 ≤ Real.exp (2 * (k : ℝ)) := by
    calc
      _ ≤ (Real.exp (k : ℝ)) ^ 2 := pow_le_pow_left₀ hk0 hkexp 2
      _ = _ := by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (k : ℝ) 2).symm
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcat : catalanSemicircleMoment k ≤ Real.exp (k : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ k := catalanSemicircleMoment_le_two_pow k
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) htwo k
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one]
  calc
    _ ≤ Real.exp (2 * (k : ℝ)) * Real.exp (k : ℝ) :=
      mul_le_mul hk2 hcat (catalanSemicircleMoment_nonneg k) (Real.exp_nonneg _)
    _ = Real.exp (3 * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ)])

/-- The entire finite-label ideal error, uniformly in positive even or odd
arity. Odd arities have no actual ideal overlap. -/
private theorem normalized_ideal_catalan_error_le {d m k D : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hk : 0 < k) (f : DerivationTree →₀ ℝ)
    (hf : Separated f) (hcost : ∀ t ∈ f.support, t.cost ≤ D) {γ : ℝ}
    (hγ : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2) (hvar : leadingVariance γ f = 1) :
    |idealTraceContribution d m f k / d - catalanSemicircleMoment k| ≤
      (9 * ((k * D : ℕ) : ℝ) ^ 2 * (1 / d + 1 / m)) * catalanSemicircleMoment k := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · cases n with
    | zero => omega
    | succ q =>
      have heven : Even (2 * (q + 1)) := ⟨q + 1, by omega⟩
      have hreference : catalanSemicircleMoment (2 * (q + 1)) = (catalan (q + 1) : ℝ) := by
        rw [catalanSemicircleMoment, ite_eq_left heven, show 2 * (q + 1) / 2 = q + 1 by omega]
      rw [hreference]
      have hh := idealTraceContribution_catalan_error_le hd hm f hf hcost hγ q
      rw [hvar, one_pow, mul_one] at hh
      have heq : idealTraceContribution d m f (2 * (q + 1)) / d - (catalan (q + 1) : ℝ) =
          (idealTraceContribution d m f (2 * (q + 1)) - d * (catalan (q + 1) : ℝ)) / d := by
        field_simp [hdR.ne']
      rw [heq, abs_div, abs_of_pos hdR]
      calc
        _ ≤ ((9 * (((2 * (q + 1)) * D : ℕ) : ℝ) ^ 2 * (1 / d + 1 / m)) *
            ((d : ℝ) * (catalan (q + 1) : ℝ))) / d :=
          div_le_div_of_nonneg_right hh hdR.le
        _ = _ := by field_simp [hdR.ne']
  · have hodd : Odd (2 * n + 1) := ⟨n, by omega⟩
    rw [idealTraceContribution_odd_eq_zero f hodd, catalanSemicircleMoment,
      ite_eq_right (Nat.not_even_iff_odd.mpr hodd), zero_div, sub_zero, abs_zero, mul_zero]

private theorem coefficientMomentFactor_plain_le {q Dv : ℕ}
    (hq : 1 ≤ q) (hDv : 0 < Dv) (A : ℝ) :
    (max 1 A) ^ (3 * Dv) ≤ coefficientMomentFactor (max 1 A) (q : ℝ) Dv ∧
      (Dv : ℝ) ^ 2 ≤ coefficientMomentFactor (max 1 A) (q : ℝ) Dv := by
  have hB : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have hB0 : (0 : ℝ) ≤ max 1 A := zero_le_one.trans hB
  have h3 : max 1 A ≤ 3 * max 1 A := by linarith
  have hbase : (1 : ℝ) ≤ 3 * max 1 A := by linarith
  have hpow : (1 : ℝ) ≤ (3 * max 1 A) ^ (3 * Dv) := one_le_pow₀ hbase
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDvR : (1 : ℝ) ≤ Dv := by exact_mod_cast hDv
  have hprod : (Dv : ℝ) ≤ (q : ℝ) * Dv :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hqR
  have hprod1 : (1 : ℝ) ≤ (q : ℝ) * Dv := hDvR.trans hprod
  have hsq1 : (1 : ℝ) ≤ ((q : ℝ) * Dv) ^ 2 := one_le_pow₀ hprod1
  have hsq : (Dv : ℝ) ^ 2 ≤ ((q : ℝ) * Dv) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2
  constructor
  · unfold coefficientMomentFactor
    exact (pow_le_pow_left₀ hB0 h3 _).trans
      (le_mul_of_one_le_right (by positivity) hsq1)
  · unfold coefficientMomentFactor
    exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hpow)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `convolution_moment_transfer` -/

section

/-! # Moment transfer through the complete actual collision convolution -/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion

private theorem convolution_range_radius_eq (j : ℕ) :
    (∑ s ∈ Finset.range j, ((j-s : ℕ) : ℝ)*(2 : ℝ)^s) =
      (2 : ℝ)^(j+1)-(j : ℝ)-2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ s ∈ Finset.range j, ((j+1-s : ℕ) : ℝ)*(2 : ℝ)^s) =
        (∑ s ∈ Finset.range j, ((j-s : ℕ) : ℝ)*(2 : ℝ)^s)+
          ∑ s ∈ Finset.range j, (2 : ℝ)^s := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hnat : j+1-s = (j-s)+1 := by have := Finset.mem_range.mp hs; omega
      rw [hnat,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hg := geom_sum_mul_add (1 : ℝ) j
    norm_num at hg
    rw [he,ih]
    simp only [Nat.add_sub_cancel_left,Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith

theorem convolution_radius_sum_le (j : ℕ) :
    (∑ s ∈ Finset.Ico 1 j, ((j-s : ℕ) : ℝ)*(2 : ℝ)^s) ≤ (2 : ℝ)^(j+1) := by
  have hs : Finset.Ico 1 j ⊆ Finset.range j := by
    intro s hs
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun s _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))).trans
  rw [convolution_range_radius_eq]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- Prefixes and collisions retain their own actual moments before the
weighted finite convolution sum. -/
theorem semicircleError_norm_moment_of_collision_bounds {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q) (hj : 0 < j) {B : ℝ} (hB : 0 < B)
    (hprefix : ∀ n : ℕ, n ≤ j →
      (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖^(4*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*((n+1 : ℕ) : ℝ)^(4*q))
    (hcollision : ∀ s ∈ Finset.Ico 1 j,
      (∫ v, ‖semicircleCollision f s v‖^(4*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*(B*(2 : ℝ)^s)^(4*q)) :
    (∫ v, ‖semicircleError f j v‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*(2*B*(2 : ℝ)^j)^(2*q) := by
  let r : ℕ → ℝ := fun s => ((j-1-s+1 : ℕ) : ℝ)*(B*(2 : ℝ)^s)
  have hr (s : ℕ) (hs : s ∈ Finset.Ico 1 j) : 0 < r s := by dsimp only [r]; positivity
  have hmoment (s : ℕ) (hs : s ∈ Finset.Ico 1 j) :
      (∫ v, ‖collisionConvolutionTerm f j s v‖^(2*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*(r s)^(2*q) := by
    exact integral_norm_mul_even_le_of_four
      (fun v => aeval (evaluate v f) (varianceChebyshev 1 (j-1-s)))
      (fun v => semicircleCollision f s v)
      (by positivity) (mul_pos hB (by positivity))
      (integrable_polynomial_matrix_norm_four_mul _
        (matrix_aeval_isPolyFn (evaluate_isPolyFn f) _) hq)
      (integrable_polynomial_matrix_norm_four_mul _ (semicircleCollision_isPolyFn f s) hq)
      (hprefix _ (by omega)) (hcollision s hs)
  have hsum := integral_norm_sum_pow_le_of_radii (Finset.Ico 1 j)
    (collisionConvolutionTerm f j) r (show 0 < 2*q by omega) hr
    (fun s _ => integrable_polynomial_matrix_norm_pow _ (collisionConvolutionTerm_isPolyFn f j s) _)
    hmoment
  have he (v : Fin m → Fin d → ℝ) : semicircleError f j v =
      ∑ s ∈ Finset.Ico 1 j, collisionConvolutionTerm f j s v := by
    simpa only [collisionConvolutionTerm] using semicircleError_eq_collision_sum f hj v
  simp_rw [← he] at hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀
    (Finset.sum_nonneg (fun s hs => (hr s hs).le))
  have hrad : (∑ s ∈ Finset.Ico 1 j, r s) =
      B*∑ s ∈ Finset.Ico 1 j, ((j-s : ℕ) : ℝ)*(2 : ℝ)^s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hn : j-1-s+1 = j-s := by have := Finset.mem_Ico.mp hs; omega
    dsimp only [r]
    rw [hn]
    ring
  rw [hrad]
  calc
    _ ≤ B*(2 : ℝ)^(j+1) := mul_le_mul_of_nonneg_left (convolution_radius_sum_le j) hB.le
    _ = _ := by rw [pow_succ]; ring

/-- The only additional dimension in the operator-norm trace comparison
is paid at logarithmic trace order. -/
theorem semicircleError_trace_moment_of_collision_bounds {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) (hq : 0 < q) (hj : 0 < j) {B : ℝ} (hB : 0 < B)
    (hdim : (d : ℝ)+1 ≤ (2 : ℝ)^(2*q))
    (hprefix : ∀ n : ℕ, n ≤ j →
      (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 n)‖^(4*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*((n+1 : ℕ) : ℝ)^(4*q))
    (hcollision : ∀ s ∈ Finset.Ico 1 j,
      (∫ v, ‖semicircleCollision f s v‖^(4*q) ∂gaussianSample d m) ≤
        ((d : ℝ)+1)*(B*(2 : ℝ)^s)^(4*q)) :
    (∫ v, (semicircleError f j v^(2*q)).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(4*B*(2 : ℝ)^j)^(2*q) := by
  have hm := semicircleError_norm_moment_of_collision_bounds f hq hj hB hprefix hcollision
  have hi : Integrable (fun v : Fin m → Fin d → ℝ => ‖semicircleError f j v‖^(2*q))
      (gaussianSample d m) :=
    integrable_polynomial_matrix_norm_pow (semicircleError f j) (semicircleError_isPolyFn f j) (2*q)
  calc
    _ ≤ ∫ v, (d : ℝ)*‖semicircleError f j v‖^(2*q) ∂gaussianSample d m :=
      integral_mono ((IsPolyFn.trace_pow (semicircleError_isPolyFn f j) _).integrable)
        (hi.const_mul _) (fun v => symmetric_trace_even_le_norm (semicircleError_isSymm f j v) q)
    _ = (d : ℝ)*(∫ v, ‖semicircleError f j v‖^(2*q) ∂gaussianSample d m) := integral_const_mul _ _
    _ ≤ (d : ℝ)*(((d : ℝ)+1)*(2*B*(2 : ℝ)^j)^(2*q)) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)
    _ ≤ (d : ℝ)*((2 : ℝ)^(2*q)*(2*B*(2 : ℝ)^j)^(2*q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdim (by positivity)) (Nat.cast_nonneg d)
    _ = _ := by rw [← mul_pow]; congr 1; congr 1; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
