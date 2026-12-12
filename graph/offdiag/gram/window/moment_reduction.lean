import graph.mp.orthogonal_window_criterion
import graph.offdiag.gram.trace.wick
import graph.polynomial.matrix_norm_moments

/-! # Actual MP confinement reduces to an exact orthogonal Wick moment

Both spectral edges are detected before Markov's inequality. The numerator
is the genuine signed finite Wick formula for the square of the original
orthogonal polynomial; its cancellation is retained exactly.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

noncomputable def offdiagGramOrthogonalSquareWickMoment (d m : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ j∈Finset.range (((mpOrthogonal γ n)^2).natDegree+1),
    ((mpOrthogonal γ n)^2).coeff j*offdiagGramTraceWickMoment j d m

theorem offdiagGram_polynomial_isPolyFn {d m : ℕ} (p : ℝ[X]) (a b : Fin m) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => (aeval (offdiagGram v) p) a b) := by
  simp_rw [Polynomial.aeval_eq_sum_range,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact IsPolyFn.sum _ (fun j _ =>
    (IsPolyFn.matrix_pow (fun i l => offdiagGram_isPolyFn i l) j a b).smul (p.coeff j))

theorem offdiagGram_polynomial_isSymm {d m : ℕ} (v : Fin m → Fin d → ℝ) (p : ℝ[X]) :
    (aeval (offdiagGram v) p).IsSymm := by
  change (aeval (offdiagGram v) p).transpose=aeval (offdiagGram v) p
  simp only [Polynomial.aeval_eq_sum_range,Matrix.transpose_sum,Matrix.transpose_smul,
    Matrix.transpose_pow,(offdiagGram_isSymm v).eq]

/-- The exact nonnegative square trace, with all polynomial signs preserved. -/
theorem integral_offdiagGram_orthogonal_square_trace_eq {d m : ℕ} (γ : ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ,((aeval (offdiagGram v) (mpOrthogonal γ n))^2).trace
      ∂gaussianSample d m)=offdiagGramOrthogonalSquareWickMoment d m γ n := by
  simp_rw [←map_pow]
  exact integral_offdiagGram_polynomial_trace_eq _

/-- No spectral failure bound or moment estimate is assumed. The remaining
quantity is one explicit signed sum of actual original-slot Wick counts. -/
theorem offdiagGram_window_failure_le_orthogonal_Wick_moment {d m : ℕ}
    {γ R : ℝ} (hγ : 0 < γ) (hR : 1 ≤ R) (n : ℕ) :
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*R)} ≤
      ENNReal.ofReal (offdiagGramOrthogonalSquareWickMoment d m γ n/
        ((Real.sqrt γ*(2*R-1))^n)^2) := by
  let p := mpOrthogonal γ n
  let B : ℝ := (Real.sqrt γ*(2*R-1))^n
  have hB : 0 < B := pow_pos (mul_pos (Real.sqrt_pos.mpr hγ) (by linarith)) n
  have hden : 0 < B^2 := sq_pos_of_pos hB
  let M := fun v : Fin m → Fin d → ℝ => aeval (offdiagGram v) p
  have hpoly (a b : Fin m) : IsPolyFn (fun v => M v a b) := offdiagGram_polynomial_isPolyFn p a b
  have hnorm := integrable_polynomial_matrix_norm_pow M hpoly 2
  have htrace := (IsPolyFn.trace_pow hpoly 2).integrable
  have hpoint (v : Fin m → Fin d → ℝ) : ‖M v‖^2 ≤ ((M v)^2).trace := by
    simpa only [show 2*1=2 by decide] using
      norm_even_le_symmetric_trace (offdiagGram_polynomial_isSymm v p) (show 0 < 1 by decide)
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*R)) :
      1 ≤ ‖M v‖^2/B^2 := by
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hB.le
      (mpOrthogonal_norm_lower_of_window_failure (offdiagGram_isSymm v) hγ hR n hv) 2
  calc
    _ ≤ ENNReal.ofReal (∫ v,‖M v‖^2/B^2 ∂gaussianSample d m) :=
      (hnorm.div_const _).measure_le_integral
        (Filter.Eventually.of_forall (fun v => div_nonneg (sq_nonneg _) hden.le)) hsub
    _ ≤ ENNReal.ofReal ((∫ v,((M v)^2).trace ∂gaussianSample d m)/B^2) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact div_le_div_of_nonneg_right (integral_mono hnorm htrace hpoint) hden.le
    _=_ := by rw [integral_offdiagGram_orthogonal_square_trace_eq]

end EllipsoidFitting.Graph.CompressedLiftGram
