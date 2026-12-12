import random_matrix.poly_null
import random_matrix.gaussian

/-!
# Hermite contractions

This module collects the following parts, each in its own section:

- `dimension_count`: Dimension counting
- `hermite_contractions`: Gaussian Hermite contraction recurrence
-/

/-! ## `dimension_count` -/

section

/-!
# Dimension counting

The rank-one forms `vᵢ vᵢᵀ` live in the `d(d+1)/2`-dimensional space of symmetric matrices
(lem:M-inverse). Hence:

* `gaussianSample_gram_singular`: for `m ≤ d(d+1)/2`, `M` is almost surely invertible;
* `tendsto_gaussianSample_gram_singular_of_le`: if `m(d) ≤ (1 + ε(d)) d²/4` with `ε → 0`, then
  eventually `m(d) ≤ d(d+1)/2`, so `P(M singular) → 0` (used in
  `quantitative/sharpened_main.lean` on both sides of the threshold).

## Proof outline

The probabilistic statement reduces, via `MvPolynomial.measure_pi_zeroSet_eq_zero`
(`random_matrix/poly_null.lean`; Gaussians have no atoms), to exhibiting one configuration where
`det M` does not vanish: the points `e_a` and `e_a + e_b` (`a < b`), whose rank-one forms are
linearly independent.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-! ### The dimension of the symmetric matrices: `|Sym2 (Fin d)| = d(d+1)/2` -/

/-- `|Sym2 (Fin d)| = d(d+1)/2`, the dimension of the space of symmetric `d × d` matrices. -/
theorem card_sym2_fin (d : ℕ) : Fintype.card (Sym2 (Fin d)) = d * (d + 1) / 2 := by
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-! ### A nondegenerate configuration

For `z = s(a, b) ∈ Sym2 (Fin d)` let `p_z = e_a + e_b` if `a ≠ b` and `p_z = e_a` if `a = b`.
The `d(d+1)/2` rank-one forms `p_z p_zᵀ` are linearly independent: the `(a, b)` entry with
`a ≠ b` detects `z = s(a, b)` only, and then the `(a, a)` entry detects `z = s(a, a)`. -/

/-- The witness point `p_z`: the indicator vector of the (one or two) elements of `z`. -/
private noncomputable def symPt (z : Sym2 (Fin d)) : Fin d → ℝ := fun c => if c ∈ z then 1 else 0

/-- The forms `p_z p_zᵀ`, for distinct `z`, are linearly independent. -/
private theorem linearIndependent_symPt {n : ℕ} (f : Fin n → Sym2 (Fin d))
    (hf : Function.Injective f) :
    LinearIndependent ℝ (fun i => vecMulVec (symPt (f i)) (symPt (f i))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hent : ∀ a b, ∑ i, g i * (if a ∈ f i ∧ b ∈ f i then 1 else 0) = 0 := by
    intro a b
    have := congrFun (congrFun hg a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, symPt, smul_eq_mul,
      Matrix.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    by_cases ha : a ∈ f i <;> by_cases hb : b ∈ f i <;> simp [ha, hb]
  have hmk : ∀ z : Sym2 (Fin d), ∃ a b, z = s(a, b) := Sym2.ind fun a b => ⟨a, b, rfl⟩
  have hoff : ∀ i, ¬ (f i).IsDiag → g i = 0 := by
    intro i hi
    obtain ⟨a, b, hab⟩ := hmk (f i)
    have hne : a ≠ b := fun h => hi (by rw [hab, Sym2.mk_isDiag_iff]; exact h)
    have := hent a b
    simp only [Sym2.mem_and_mem_iff hne, ← hab, hf.eq_iff, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  intro i
  by_cases hi : (f i).IsDiag
  · obtain ⟨a, b, hab⟩ := hmk (f i)
    have hab' : a = b := by rw [hab, Sym2.mk_isDiag_iff] at hi; exact hi
    subst hab'
    have := hent a a
    rw [← this]
    symm
    rw [Finset.sum_eq_single i]
    · simp [hab]
    · intro j _ hji
      by_cases haj : a ∈ f j
      · have hj : ¬ (f j).IsDiag := by
          intro hdiag
          apply hji
          apply hf
          rw [hab, ← Sym2.other_spec haj]
          rw [← Sym2.other_spec haj, Sym2.mk_isDiag_iff] at hdiag
          rw [← hdiag]
        simp [hoff j hj]
      · simp [haj]
    · simp
  · exact hoff i hi

/-- For `m ≤ d(d+1)/2` some configuration has `det M ≠ 0` (use `m` distinct points `p_z`). -/
private theorem exists_gram_det_ne_zero (h : m ≤ d * (d + 1) / 2) :
    ∃ v : Fin m → Fin d → ℝ, (gramMatrix v).det ≠ 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Sym2 (Fin d))
    (by rw [Fintype.card_fin, card_sym2_fin]; exact h)
  refine ⟨fun i => symPt (f i), ?_⟩
  rw [← isUnit_iff_ne_zero, isUnit_gram_iff_linearIndependent]
  exact linearIndependent_symPt f f.injective

/-! ### Polynomiality and the Gaussian measure -/

open MvPolynomial in
/-- The polynomial `det M(X)` in the `m d` coordinates `X (i, a)` of the points, where
`M(u)ᵢⱼ = ⟨uᵢ, uⱼ⟩²`. -/
private noncomputable def gramDetPoly (d m : ℕ) : MvPolynomial (Fin m × Fin d) ℝ :=
  (Matrix.of fun i j : Fin m => (∑ a : Fin d, X (i, a) * X (j, a)) ^ 2).det

/-- Evaluating `gramDetPoly` at the coordinates of `v` gives `det M(v)`. -/
private theorem eval_gramDetPoly (v : Fin m → Fin d → ℝ) :
    MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) (gramDetPoly d m) =
      (gramMatrix v).det := by
  rw [gramDetPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [gramMatrix_apply, dotProduct]

/-- For `d > 0`, the zero set of a nonzero polynomial in the coordinates of the sample is
`gaussianSample`-null: uncurrying identifies the sample with an i.i.d. product of `𝒩(0, 1/d)`
(`gaussianSample_eq_map_curry`), which has no atoms. -/
private theorem gaussianSample_zeroSet (hd : 0 < d) (P : MvPolynomial (Fin m × Fin d) ℝ)
    (hP : P ≠ 0) :
    gaussianSample d m {v | MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (d : ℝ≥0)⁻¹) (by simpa using hd.ne')
  rw [← gaussianSample_eq_map_curry, MeasurableEquiv.map_apply]
  exact MvPolynomial.measure_pi_zeroSet_eq_zero _ P hP

/-! ### Main statements -/

/-- For `m ≤ d(d+1)/2`, `M` is almost surely invertible: `det M` is a polynomial in the
coordinates of the points, nonzero by `exists_gram_det_ne_zero`. (For `d = 0` we have `m = 0`
and `M` is the empty matrix.)

Paper: M invertible w.h.p. (lem:M-inverse, Cor. "M invertible"). -/
theorem gaussianSample_gram_singular (h : m ≤ d * (d + 1) / 2) :
    gaussianSample d m {v | ¬ IsUnit (gramMatrix v).det} = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : m = 0 := by simpa using h
    convert measure_empty (μ := gaussianSample 0 0)
    simp
  obtain ⟨v₀, hv₀⟩ := exists_gram_det_ne_zero h
  have hP : gramDetPoly d m ≠ 0 := by
    intro hP
    apply hv₀
    rw [← eval_gramDetPoly, hP, map_zero]
  refine measure_mono_null (fun v hv => ?_) (gaussianSample_zeroSet hd _ hP)
  simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hv ⊢
  rw [eval_gramDetPoly]
  exact hv

/-- If `m(d) ≤ (1 + ε(d)) d² / 4` eventually with `ε(d) → 0`, then `M` is invertible with
probability `→ 1`: eventually `m(d) ≤ d(d+1)/2`, and then `M` is singular with probability `0`.

Paper: M invertible w.h.p. (lem:M-inverse, Cor. "M invertible"). -/
theorem tendsto_gaussianSample_gram_singular_of_le {ε : ℕ → ℝ} {m : ℕ → ℕ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hm : ∀ᶠ d in atTop, (m d : ℝ) ≤ (1 + ε d) * (d : ℝ) ^ 2 / 4) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ IsUnit (gramMatrix v).det}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm, (tendsto_order.1 hε).2 1 one_pos] with d h1 h2
  refine (gaussianSample_gram_singular ?_).symm
  have h3 : (m d : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by nlinarith [sq_nonneg (d : ℝ)]
  have h4 : (m d : ℝ) * 2 ≤ (d * (d + 1) : ℕ) := by
    push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have h5 : m d * 2 ≤ d * (d + 1) := by exact_mod_cast h4
  omega

end EllipsoidFitting

end

/-! ## `hermite_contractions` -/

section

/-!
# Gaussian Hermite contraction recurrence

Polynomial Gaussian integration by parts follows from the exact scalar moment
recurrence, including variance zero. Applied to the raising identity for the
sample Hermite polynomials, it removes one distinguished Hermite slot and
contracts it with one of the other factors. This is the analytic recurrence
needed by the restricted Wick-pairing expansion.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph

@[simp] theorem gaussianIntegral_X_pow (v : ℝ≥0) (n : ℕ) :
    gaussianIntegral v (X ^ n) = ∫ x : ℝ, x ^ n ∂gaussianReal 0 v := by
  simp [gaussianIntegral]

/-- Polynomial Gaussian integration by parts, valid also for the Dirac Gaussian. -/
theorem gaussianIntegral_X_mul (v : ℝ≥0) (p : ℝ[X]) :
    gaussianIntegral v (X * p) = (v : ℝ) * gaussianIntegral v p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero => simp [mul_comm (X : ℝ[X]) (C a), gaussianIntegral_C_mul]
    | succ n =>
      rw [show X * (C a * X ^ (n + 1)) = C a * X ^ (n + 2) by ring]
      simp only [derivative_mul, derivative_C, zero_mul, zero_add,
        derivative_X_pow_succ, gaussianIntegral_C_mul,
        gaussianIntegral_X_pow]
      rw [integral_gaussian_pow_add_two]
      push_cast
      ring

/-- A predecessor form of the defining three-term recurrence, including index zero. -/
theorem sampleHermite_step (d n : ℕ) :
    sampleHermite d (n + 1) = X * sampleHermite d n -
      C ((n : ℝ) / d) * sampleHermite d (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    change sampleHermite d (n + 2) = X * sampleHermite d (n + 1) -
      C (((n + 1 : ℕ) : ℝ) / d) * sampleHermite d n
    rw [Nat.cast_add, Nat.cast_one]
    rfl

/-- Differentiating removes any one of the identically labeled slots. -/
theorem sampleHermite_derivative (d n : ℕ) :
    (sampleHermite d n).derivative = C (n : ℝ) * sampleHermite d (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [sampleHermite, derivative_sub, derivative_mul, derivative_X, one_mul,
      derivative_mul, derivative_C, zero_mul, zero_add, ih0, ih1]
    simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
    rw [sampleHermite_step d n]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, div_eq_mul_inv,
      map_mul, map_add, map_one, C_ofNat]
    ring

/-- The raising identity exposes the Gaussian integration-by-parts cancellation. -/
theorem sampleHermite_raising (d n : ℕ) :
    sampleHermite d (n + 1) = X * sampleHermite d n -
      C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative := by
  rw [sampleHermite_step, sampleHermite_derivative]
  simp only [div_eq_mul_inv, map_mul]
  ring

/-- Contract a distinguished Hermite slot against an arbitrary polynomial. -/
theorem gaussianIntegral_hermite_succ_mul (d n : ℕ) (p : ℝ[X]) :
    gaussianIntegral (d : ℝ≥0)⁻¹ (sampleHermite d (n + 1) * p) =
      (d : ℝ)⁻¹ * gaussianIntegral (d : ℝ≥0)⁻¹
        (sampleHermite d n * p.derivative) := by
  rw [sampleHermite_raising, sub_mul, map_sub]
  rw [show X * sampleHermite d n * p = X * (sampleHermite d n * p) by ring,
    gaussianIntegral_X_mul, derivative_mul, map_add]
  rw [show C ((d : ℝ)⁻¹) * (sampleHermite d n).derivative * p =
    C ((d : ℝ)⁻¹) * ((sampleHermite d n).derivative * p) by ring,
    gaussianIntegral_C_mul]
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  ring

/-- The full finite-product contraction recurrence. The coefficient `k j` counts
the choices of the partner slot; the erased product leaves every other factor
unchanged. A zero-index factor contributes zero without a positivity hypothesis. -/
theorem gaussianIntegral_hermite_product_succ {ι : Type*} [Fintype ι]
    (d n : ℕ) (k : ι → ℕ) :
    gaussianIntegral (d : ℝ≥0)⁻¹
      (sampleHermite d (n + 1) * ∏ i, sampleHermite d (k i)) =
      (d : ℝ)⁻¹ * ∑ j, (k j : ℝ) *
        gaussianIntegral (d : ℝ≥0)⁻¹
          (sampleHermite d n * sampleHermite d (k j - 1) *
            ∏ i ∈ Finset.univ.erase j, sampleHermite d (k i)) := by
  classical
  rw [gaussianIntegral_hermite_succ_mul, derivative_prod_finset,
    Finset.mul_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sampleHermite_derivative]
  rw [show sampleHermite d n *
      ((∏ i ∈ Finset.univ.erase j, sampleHermite d (k i)) *
        (C (k j : ℝ) * sampleHermite d (k j - 1))) =
      C (k j : ℝ) * (sampleHermite d n * sampleHermite d (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, sampleHermite d (k i)) by ring]
  exact gaussianIntegral_C_mul _ _ _

/-- The same contraction recurrence as an equality of the actual scalar Gaussian
expectations, ready for induction against a pairing-deletion cardinality formula. -/
theorem integral_sampleHermite_product_succ {ι : Type*} [Fintype ι]
    (d n : ℕ) (k : ι → ℕ) :
    (∫ x : ℝ, (sampleHermite d (n + 1)).eval x *
      ∏ i, (sampleHermite d (k i)).eval x ∂gaussianReal 0 (d : ℝ≥0)⁻¹) =
      (d : ℝ)⁻¹ * ∑ j, (k j : ℝ) *
        ∫ x : ℝ, (sampleHermite d n).eval x * (sampleHermite d (k j - 1)).eval x *
          ∏ i ∈ Finset.univ.erase j, (sampleHermite d (k i)).eval x
            ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
  simpa [gaussianIntegral, eval_mul, eval_prod] using
    gaussianIntegral_hermite_product_succ d n k

end EllipsoidFitting.Graph

end
