import graph.graph.isotropy
import graph.cyclic_bool_cut_count
import graph.horizontal.norm_deficit
import graph.horizontal.scaling
import linalg.psd

/-!
# Bias

This module collects the following parts, each in its own section:

- `bias_two`: The complete arity-two semicircle matrix bias
- `bias_moment_transfer`: Transfer from finite trace-moment errors to the actual semicircle bias
-/

/-! ## `bias_two` -/

section

/-!
# The complete arity-two semicircle matrix bias

This is a quantitative bound for the actual whole residual at arity two.
Gaussian signed-permutation invariance makes its mean a scalar matrix. Its
scalar is the actual normalized second trace moment minus one, whose entire
finite-label loss is bounded after collecting signed coefficients by graph
isomorphism class.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem semicircleBias_eq_scalar_identity {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) :
    semicircleBias d m f j =
      ((∫ v : Fin m → Fin d → ℝ,
        (aeval (evaluate v f) (varianceChebyshev 1 j)).trace ∂gaussianSample d m) / d) •
        (1 : Mat d) := by
  rw [semicircleBias_eq_polynomial_mean f hj]
  exact integral_aeval_evaluate_eq_scalar_identity f (varianceChebyshev 1 j)

theorem semicircleBias_two_eq_second_trace {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (hd : 0 < d) :
    semicircleBias d m f 2 =
      ((∫ v : Fin m → Fin d → ℝ,
        (evaluate v f ^ 2).trace ∂gaussianSample d m) / d - 1) • (1 : Mat d) := by
  rw [semicircleBias_eq_scalar_identity f (by norm_num : 0 < 2)]
  congr 1
  have heval (v : Fin m → Fin d → ℝ) :
      aeval (evaluate v f) (varianceChebyshev 1 2) = evaluate v f ^ 2 - 1 := by
    simp [varianceChebyshev, pow_two]
  simp_rw [heval, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  rw [integral_sub (evaluate_trace_pow_integrable f 2) (integrable_const _)]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [sub_div, hdR]

theorem scalar_identity_QFBound {d : ℕ} {c B : ℝ} (hc : |c| ≤ B) :
    QFBound (c • (1 : Mat d)) B := by
  refine ⟨isSymm_one.smul c, ?_⟩
  intro x
  have hx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right hc hx

/-- The full matrix bias at arity two, uniformly for all signed proper graph
expansions of normalized leading variance and the indicated vertex budget. -/
theorem semicircleBias_two_QFBound
    (f : DerivationTree →₀ ℝ) {d m Dv : ℕ} (hd : 0 < d) (hm : 0 < m) {γ : ℝ}
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ Dv)
    (hvar : leadingVariance γ f = 1) :
    QFBound (semicircleBias d m f 2) ((Dv : ℝ) ^ 2 / d + (Dv : ℝ) ^ 2 / m) := by
  rw [semicircleBias_two_eq_second_trace f hd]
  apply scalar_identity_QFBound
  have h := evaluate_second_trace_deficit_le f hd hm hratio hsize hvar
  rw [abs_of_nonpos (by linarith [h.1] :
    (∫ v : Fin m → Fin d → ℝ, (evaluate v f ^ 2).trace ∂gaussianSample d m) / d - 1 ≤ 0)]
  linarith [h.2]

/-- The complete second-mode bias for a nearly normalized signed expansion. The variance
defect adds to the two finite-label losses without an absolute coefficient budget. -/
theorem semicircleBias_two_QFBound_of_variance
    (f : DerivationTree →₀ ℝ) {d m V : ℕ} (hd : 0 < d) (hm : 0 < m) {γ ε : ℝ}
    (hratio : (m : ℝ) / (d : ℝ)^2 = γ/2)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V)
    (hv : 0 < leadingVariance γ f) (hl : 1-ε ≤ leadingVariance γ f)
    (hu : leadingVariance γ f ≤ 1) :
    QFBound (semicircleBias d m f 2) (ε + ((V : ℝ)^2/d + (V : ℝ)^2/m)) := by
  let σ := leadingVariance γ f
  let g := (Real.sqrt σ)⁻¹ • f
  let x := (∫ v : Fin m → Fin d → ℝ, (evaluate v f ^ 2).trace ∂gaussianSample d m) / d
  let B := (V : ℝ)^2/d + (V : ℝ)^2/m
  have hx := evaluate_second_trace_deficit_le g hd hm hratio
    (fun t ht => hsize t (Finsupp.support_smul ht)) (leadingVariance_normalize γ f hv)
  have he : (∫ v : Fin m → Fin d → ℝ, (evaluate v g ^ 2).trace ∂gaussianSample d m) / d = x / σ := by
    dsimp only [g, x]
    simp only [map_smul, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, integral_const_mul,
      inv_pow, Real.sq_sqrt (show 0 ≤ σ from hv.le)]
    ring
  rw [he] at hx
  change 0 ≤ 1 - x/σ ∧ 1 - x/σ ≤ B at hx
  have hhigh : x ≤ σ := (div_le_one hv).mp (by linarith [hx.1])
  have hlow : (1-B)*σ ≤ x := (le_div_iff₀ hv).mp (by linarith [hx.2])
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB := mul_le_of_le_one_right hB0 hu
  change 1-ε ≤ σ at hl
  change σ ≤ 1 at hu
  change B*σ ≤ B at hB
  rw [semicircleBias_two_eq_second_trace f hd]
  apply scalar_identity_QFBound
  change |x-1| ≤ ε+B
  rw [abs_of_nonpos (by linarith only [hhigh,hu])]
  linarith only [hl,hlow,hB]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `bias_moment_transfer` -/

section

/-!
# Transfer from finite trace-moment errors to the actual semicircle bias

The Gaussian mean of every positive horizontal chain vanishes, while isotropy
makes the polynomial mean a scalar identity. Semicircle orthogonality cancels
the reference polynomial mean exactly. Consequently the actual whole bias is
a coefficient-weighted sum of normalized trace-moment discrepancies. The
coefficient mass is at most `2^j`, giving an explicit uniform-error transfer.

These are deterministic analytic implications of explicit moment-error
hypotheses. They do not establish the missing uniform collision estimate.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

/-- The actual normalized Gaussian trace moment, including order zero. -/
noncomputable def expectedNormalizedTraceMoment (d m : ℕ)
    (f : DerivationTree →₀ ℝ) (k : ℕ) : ℝ :=
  (∫ v : Fin m → Fin d → ℝ, (evaluate v f ^ k).trace ∂gaussianSample d m) / d

/-- The reference moment of the actual variance-one semicircle density. -/
noncomputable def unitSemicircleMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * semicircleDensity x

private theorem varianceChebyshev_one_eq_scaled (j : ℕ) :
    varianceChebyshev 1 j = scaledChebyshevSequence j := by
  apply Polynomial.funext
  intro x
  rw [varianceChebyshev_eval 1 (by norm_num), scaledChebyshevSequence_eval]
  simp only [Real.sqrt_one, one_pow, one_mul, mul_one]

private theorem varianceChebyshev_one_natDegree (j : ℕ) :
    (varianceChebyshev 1 j).natDegree = j := by
  rw [varianceChebyshev_one_eq_scaled]
  exact scaledChebyshevSequence.natDegree_eq j

/-- The actual semicircle law annihilates every positive monic second-kind
Chebyshev polynomial. This cancellation is proved from orthogonality. -/
theorem integral_varianceChebyshev_one_eq_zero {j : ℕ} (hj : 0 < j) :
    (∫ x : ℝ, (varianceChebyshev 1 j).eval x * semicircleDensity x) = 0 := by
  have heval (x : ℝ) : (varianceChebyshev 1 j).eval x =
      (Chebyshev.U ℝ j).eval (x / 2) := by
    rw [varianceChebyshev_one_eq_scaled, scaledChebyshevSequence_eval]
  simp_rw [heval]
  have h := integral_chebyshevU_mul_chebyshevU j 0
  simpa only [Nat.cast_zero, Chebyshev.U_zero, eval_one, mul_one,
    ite_eq_right (Nat.ne_of_gt hj)] using h

private theorem normalized_polynomial_trace_eq_coeff_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (p : ℝ[X]) :
    (∫ v : Fin m → Fin d → ℝ,
      (aeval (evaluate v f) p).trace ∂gaussianSample d m) / d =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * expectedNormalizedTraceMoment d m f k := by
  simp_rw [aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, Finset.sum_div, mul_div_assoc,
      expectedNormalizedTraceMoment]
  · intro k _
    exact (evaluate_trace_pow_integrable f k).const_mul _

private theorem semicircle_polynomial_integral_eq_coeff_sum (p : ℝ[X]) :
    (∫ x : ℝ, p.eval x * semicircleDensity x) =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * unitSemicircleMoment k := by
  have heval (x : ℝ) : p.eval x * semicircleDensity x =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (x ^ k * semicircleDensity x) := by
    rw [eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [heval]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, unitSemicircleMoment]
  · intro k _
    exact (integrable_mul_semicircleDensity (g := fun x : ℝ => x ^ k)
      (by fun_prop)).const_mul _

/-- Exact finite moment cancellation for the actual semicircle law. -/
theorem varianceChebyshev_semicircleMoment_sum_eq_zero {j : ℕ} (hj : 0 < j) :
    (∑ k ∈ Finset.range (j + 1),
      (varianceChebyshev 1 j).coeff k * unitSemicircleMoment k) = 0 := by
  have h := semicircle_polynomial_integral_eq_coeff_sum (varianceChebyshev 1 j)
  rw [varianceChebyshev_one_natDegree,
    integral_varianceChebyshev_one_eq_zero hj] at h
  exact h.symm

/-- The entire actual positive-arity matrix bias is a finite trace-moment
error sum. Dimension zero is also allowed. -/
theorem semicircleBias_eq_moment_discrepancies {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) :
    semicircleBias d m f j =
      (∑ k ∈ Finset.range (j + 1), (varianceChebyshev 1 j).coeff k *
        (expectedNormalizedTraceMoment d m f k - unitSemicircleMoment k)) • (1 : Mat d) := by
  rw [semicircleBias_eq_scalar_identity f hj]
  congr 1
  rw [normalized_polynomial_trace_eq_coeff_sum, varianceChebyshev_one_natDegree]
  simp only [mul_sub, Finset.sum_sub_distrib,
    varianceChebyshev_semicircleMoment_sum_eq_zero hj, sub_zero]

/-- Separate explicit finite moment errors transfer to the whole actual
matrix bias with the exact polynomial coefficient weights. -/
theorem semicircleBias_QFBound_of_moment_errors {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) (ε : ℕ → ℝ)
    (herror : ∀ k ≤ j,
      |expectedNormalizedTraceMoment d m f k - unitSemicircleMoment k| ≤ ε k) :
    QFBound (semicircleBias d m f j)
      (∑ k ∈ Finset.range (j + 1), |(varianceChebyshev 1 j).coeff k| * ε k) := by
  rw [semicircleBias_eq_moment_discrepancies f hj]
  apply scalar_identity_QFBound
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1),
        |(varianceChebyshev 1 j).coeff k *
          (expectedNormalizedTraceMoment d m f k - unitSemicircleMoment k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left (herror k (by
        have hh := Finset.mem_range.mp hk
        omega)) (abs_nonneg _)

/-- The coefficient mass of `U_j(x/2)` costs at most `2^j`. -/
theorem varianceChebyshev_one_coeff_mass_le (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), |(varianceChebyshev 1 j).coeff k|) ≤ (2 : ℝ) ^ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j, ih with
    | 0, _ => norm_num [varianceChebyshev]
    | 1, _ => norm_num [varianceChebyshev, Polynomial.coeff_X, Finset.sum_range_succ]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hz1 : (varianceChebyshev 1 n).coeff (n + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [varianceChebyshev_one_natDegree]; omega)
      have hz2 : (varianceChebyshev 1 n).coeff (n + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [varianceChebyshev_one_natDegree]; omega)
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 2 + 1),
            (|(X * varianceChebyshev 1 (n + 1)).coeff k| +
              |(varianceChebyshev 1 n).coeff k|) := by
          apply Finset.sum_le_sum
          intro k _
          rw [varianceChebyshev_add_two]
          simp only [map_one, one_mul, coeff_sub]
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le ((X * varianceChebyshev 1 (n + 1)).coeff k) 0
              ((varianceChebyshev 1 n).coeff k)
        _ = (∑ k ∈ Finset.range (n + 1 + 1), |(varianceChebyshev 1 (n + 1)).coeff k|) +
            ∑ k ∈ Finset.range (n + 1), |(varianceChebyshev 1 n).coeff k| := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_range_succ']
            simp only [coeff_X_mul, coeff_X_mul_zero, abs_zero, add_zero]
          · rw [show n + 2 + 1 = (n + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ]
            simp only [hz1, hz2, abs_zero, add_zero]
        _ ≤ (2 : ℝ) ^ (n + 1) + 2 ^ n := add_le_add h1 h0
        _ ≤ (2 : ℝ) ^ (n + 2) := by
          simp only [pow_succ]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

/-- A uniform bound on the first `j+1` normalized trace-moment errors gives
exactly the `2^j` coefficient scale in the actual whole matrix bias. -/
theorem semicircleBias_QFBound_of_uniform_moment_error {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) {ε : ℝ} (hε : 0 ≤ ε)
    (herror : ∀ k ≤ j,
      |expectedNormalizedTraceMoment d m f k - unitSemicircleMoment k| ≤ ε) :
    QFBound (semicircleBias d m f j) ((2 : ℝ) ^ j * ε) := by
  apply (semicircleBias_QFBound_of_moment_errors f hj (fun _ => ε) herror).mono
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (varianceChebyshev_one_coeff_mass_le j) hε

/-- The Catalan reference sequence. Its identification with the actual
semicircle moments is an explicit, separate finite premise in the wrapper. -/
noncomputable def catalanSemicircleMoment (k : ℕ) : ℝ :=
  if Even k then (catalan (k / 2) : ℝ) else 0

/-- Honest Catalan wrapper: no Catalan-to-semicircle identity is assumed
silently, and the substantive finite trace-moment errors remain explicit. -/
theorem semicircleBias_QFBound_of_uniform_catalan_error {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) {ε : ℝ} (hε : 0 ≤ ε)
    (hreference : ∀ k ≤ j, unitSemicircleMoment k = catalanSemicircleMoment k)
    (herror : ∀ k ≤ j,
      |expectedNormalizedTraceMoment d m f k - catalanSemicircleMoment k| ≤ ε) :
    QFBound (semicircleBias d m f j) ((2 : ℝ) ^ j * ε) := by
  apply semicircleBias_QFBound_of_uniform_moment_error f hj hε
  intro k hk
  rw [hreference k hk]
  exact herror k hk

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
