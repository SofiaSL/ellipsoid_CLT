import linalg.operators
import Mathlib

/-!
# Poly null

This module collects the following parts, each in its own section:

- `chebyshev_growth`: Chebyshev growth bounds
- `poly_fn`: Polynomial statistics of the sample
- `poly_null`: Zero sets of nonzero polynomials are null
-/

/-! ## `chebyshev_growth` -/

section

/-!
# Chebyshev growth bounds

* `chebRatio R = R + √(R² − 1)`: the growth rate of Chebyshev polynomials on `[−R, R]`
  (`one_le_chebRatio`, `chebRatio_monotoneOn`).
* `abs_chebyshevU_eval_le_chebRatio`: `|U_t(ξ)| ≤ (t + 1) ρ(R)^t` for `|ξ| ≤ R`, `R ≥ 1`. It is used
  for the spectral-edge bounds in `quantitative/spectral_edge.lean`,
  `quantitative/variance_chebyshev.lean` and `graph/original_estimates.lean`.
-/

open Polynomial

namespace EllipsoidFitting

/-- The conserved quantity of the Chebyshev recurrence:
`U_n(ξ)² − 2ξ U_n(ξ) U_{n−1}(ξ) + U_{n−1}(ξ)² = 1` for all `n ∈ ℕ` and all real `ξ`. -/
private theorem chebyshevU_eval_invariant (ξ : ℝ) (n : ℕ) :
    (Chebyshev.U ℝ n).eval ξ ^ 2
        - 2 * ξ * (Chebyshev.U ℝ n).eval ξ * (Chebyshev.U ℝ ((n : ℤ) - 1)).eval ξ
        + (Chebyshev.U ℝ ((n : ℤ) - 1)).eval ξ ^ 2 = 1 := by
  induction n with
  | zero => simp [Chebyshev.U_neg_one, Chebyshev.U_zero]
  | succ n ih =>
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have e11 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e11, e1, Chebyshev.U_add_one]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
    linear_combination ih

/-- `|U_n(ξ)| ≤ n + 1` for `|ξ| ≤ 1` and `n ∈ ℕ`. -/
private theorem abs_chebyshevU_eval_le {ξ : ℝ} (hξ : |ξ| ≤ 1) (n : ℕ) :
    |(Chebyshev.U ℝ n).eval ξ| ≤ n + 1 := by
  induction n with
  | zero => simp [Chebyshev.U_zero]
  | succ n ih =>
    have hinv := chebyshevU_eval_invariant ξ (n + 1)
    have e11 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e11] at hinv
    set a := (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval ξ
    set b := (Chebyshev.U ℝ (n : ℤ)).eval ξ
    have hξ2 : ξ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one ξ).mpr hξ
    have hsq : (a - ξ * b) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hξ2) (sq_nonneg b)]
    have habs : |a - ξ * b| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hsq
    have hξb : |ξ * b| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hξ
    calc |a| = |(a - ξ * b) + ξ * b| := by ring_nf
      _ ≤ |a - ξ * b| + |ξ * b| := abs_add_le _ _
      _ ≤ 1 + (n + 1) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-! ### The Chebyshev growth rate -/

/-- The Chebyshev growth rate `ρ(R) = R + √(R² − 1)`: for `R ≥ 1` it is the larger root of
`z + z⁻¹ = 2R`, and `|U_t| ≤ (t + 1) ρ(R)^t` on `[−R, R]`. Used for the spectral-edge bounds
(`quantitative/spectral_edge.lean`).
Junk value: for `|R| < 1` the square root is `0`, so `chebRatio R = R`.

Paper: Quantitative-sharpening note §7.2: positivity beyond the semicircle support. -/
noncomputable def chebRatio (R : ℝ) : ℝ := R + √(R ^ 2 - 1)

/-- `ρ(R) ≥ 1` for `R ≥ 1`. -/
theorem one_le_chebRatio {R : ℝ} (hR : 1 ≤ R) : 1 ≤ chebRatio R := by
  unfold chebRatio
  linarith [Real.sqrt_nonneg (R ^ 2 - 1)]

/-- `ρ` is monotone on `[1, ∞)`. (It is not monotone on `(−∞, −1]`.) -/
theorem chebRatio_monotoneOn : MonotoneOn chebRatio (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold chebRatio
  have h : a ^ 2 - 1 ≤ b ^ 2 - 1 := by nlinarith
  linarith [Real.sqrt_le_sqrt h]

/-- If `2ξ = z + w` and `z w = 1`, then `U_{n+1}(ξ) = z^{n+1} + w U_n(ξ)` (the `ℤ`-power-sum
identity `U_n(ξ) = ∑_{k ≤ n} z^{n−k} w^k`, in recursive form). -/
private theorem chebyshevU_eval_succ_eq {ξ z w : ℝ} (hsum : z + w = 2 * ξ) (hprod : z * w = 1)
    (n : ℕ) :
    (Chebyshev.U ℝ ((n : ℤ) + 1)).eval ξ = z ^ (n + 1) + w * (Chebyshev.U ℝ n).eval ξ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Chebyshev.U_one, Chebyshev.U_zero, eval_mul, eval_X,
      eval_ofNat, eval_one]
    linear_combination -hsum
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e, Chebyshev.U_add_two, e1]
    simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
    linear_combination (-(Chebyshev.U ℝ ((n : ℤ) + 1)).eval ξ) * hsum + z * ih
      + (Chebyshev.U ℝ n).eval ξ * hprod

/-- If `2ξ = z + w`, `z w = 1` and `|w| ≤ 1`, then `|U_n(ξ)| ≤ (n + 1) |z|^n`. -/
private theorem abs_chebyshevU_eval_le_of_factor {ξ z w : ℝ} (hsum : z + w = 2 * ξ)
    (hprod : z * w = 1) (hw : |w| ≤ 1) (n : ℕ) :
    |(Chebyshev.U ℝ n).eval ξ| ≤ (n + 1) * |z| ^ n := by
  have hz : 1 ≤ |z| := by
    have h1 : |z| * |w| = 1 := by rw [← abs_mul, hprod, abs_one]
    nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg z)]
  induction n with
  | zero => simp [Chebyshev.U_zero]
  | succ n ih =>
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e1, chebyshevU_eval_succ_eq hsum hprod n]
    calc |z ^ (n + 1) + w * (Chebyshev.U ℝ n).eval ξ|
        ≤ |z ^ (n + 1)| + |w * (Chebyshev.U ℝ n).eval ξ| := abs_add_le _ _
      _ = |z| ^ (n + 1) + |w| * |(Chebyshev.U ℝ n).eval ξ| := by rw [abs_pow, abs_mul]
      _ ≤ |z| ^ (n + 1) + 1 * ((n + 1) * |z| ^ n) := by gcongr
      _ ≤ |z| ^ (n + 1) + (n + 1) * |z| ^ (n + 1) := by
          rw [one_mul]
          have := pow_le_pow_right₀ hz (Nat.le_succ n)
          gcongr
      _ = ((n + 1 : ℕ) + 1) * |z| ^ (n + 1) := by push_cast; ring

/-- **Chebyshev growth bound.** `|U_t(ξ)| ≤ (t + 1) ρ(R)^t` whenever `|ξ| ≤ R`, `R ≥ 1`.
For `|ξ| ≤ 1` this is the classical `|U_t| ≤ t + 1`. For `|ξ| > 1`, write `2ξ = z + w` with
`z w = 1`, `|z| = ρ(|ξ|)`, `|w| = ρ(|ξ|)⁻¹ ≤ 1` (`z = ξ ± √(ξ² − 1)` according to the sign of `ξ`,
so no separate parity argument is needed); then `U_{n+1}(ξ) = z^{n+1} + w U_n(ξ)` (the recursive
form of `U_t(ξ) = ∑_{k ≤ t} z^{t−k} w^k`) gives `|U_t(ξ)| ≤ (t + 1) |z|^t`, and `ρ` is monotone.

Paper: Quantitative-sharpening note §7.2: positivity beyond the semicircle support. -/
theorem abs_chebyshevU_eval_le_chebRatio (t : ℕ) {R ξ : ℝ} (hR : 1 ≤ R) (hξ : |ξ| ≤ R) :
    |(Chebyshev.U ℝ t).eval ξ| ≤ (t + 1) * chebRatio R ^ t := by
  have hρ1 := one_le_chebRatio hR
  rcases le_or_gt |ξ| 1 with h1 | h1
  · calc |(Chebyshev.U ℝ t).eval ξ| ≤ (t : ℝ) + 1 := abs_chebyshevU_eval_le h1 t
      _ = (t + 1) * 1 ^ t := by simp
      _ ≤ (t + 1) * chebRatio R ^ t := by gcongr
  · -- `|ξ| > 1`: factor `2ξ = z + w`, `z w = 1`, with `|z| = ρ(|ξ|)` and `|w| = ρ(|ξ|)⁻¹ ≤ 1`.
    set s := √(ξ ^ 2 - 1) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hξ2 : 1 ≤ ξ ^ 2 := by
      rw [← sq_abs]; nlinarith
    have hss : s ^ 2 = ξ ^ 2 - 1 := Real.sq_sqrt (by linarith)
    have hsa : s ^ 2 = |ξ| ^ 2 - 1 := by rw [sq_abs]; exact hss
    have hpos : 0 < |ξ| + s := by linarith
    have hw0 : 0 ≤ |ξ| - s := by nlinarith
    have hw1 : |ξ| - s ≤ 1 := by nlinarith
    have hcr : chebRatio |ξ| = |ξ| + s := by
      simp only [chebRatio, sq_abs, hs_def]
    have hmono : chebRatio |ξ| ≤ chebRatio R :=
      chebRatio_monotoneOn (Set.mem_Ici.mpr h1.le) (Set.mem_Ici.mpr hR) hξ
    have hcr0 : 0 ≤ chebRatio |ξ| := by rw [hcr]; exact hpos.le
    -- the factorisation, in both sign cases
    obtain ⟨z, w, hsum, hprod, hw, hz⟩ : ∃ z w : ℝ, z + w = 2 * ξ ∧ z * w = 1 ∧ |w| ≤ 1 ∧
        |z| = chebRatio |ξ| := by
      rcases le_or_gt 0 ξ with hξ0 | hξ0
      · refine ⟨ξ + s, ξ - s, by ring, by linear_combination -hss, ?_, ?_⟩
        · rw [abs_of_nonneg hξ0] at hw0 hw1
          rw [abs_of_nonneg hw0]; exact hw1
        · rw [hcr, abs_of_nonneg hξ0, abs_of_nonneg (by linarith)]
      · refine ⟨ξ - s, ξ + s, by ring, by linear_combination -hss, ?_, ?_⟩
        · rw [abs_of_neg hξ0] at hw0 hw1
          rw [abs_of_nonpos (by linarith)]; linarith
        · rw [hcr, abs_of_neg hξ0, abs_of_neg (by linarith)]; ring
    calc |(Chebyshev.U ℝ t).eval ξ| ≤ (t + 1) * |z| ^ t :=
          abs_chebyshevU_eval_le_of_factor hsum hprod hw t
      _ ≤ (t + 1) * chebRatio R ^ t := by rw [hz]; gcongr

end EllipsoidFitting

end

/-! ## `poly_fn` -/

section

/-!
# Polynomial statistics of the sample

A function of the sample `v : Fin m → Fin d → ℝ` is *polynomial* (`IsPolyFn`) if it is a real
polynomial in the `m d` coordinates `v i a`. Polynomial statistics are closed under sums,
products and powers, and entrywise-polynomial matrices under matrix powers and traces. Their
integrability under the Gaussian sample is proved in `random_matrix/gaussian_poly.lean`.

## Main statements

* `IsPolyFn` and its closure lemmas (`const`, `coord`, `add`, `mul`, `smul`, `pow`, `sum`,
  `prod`).
* `IsPolyFn.matrix_pow`, `IsPolyFn.trace_pow`: entrywise-polynomial matrices are closed under
  powers and traces.
-/

open Matrix Polynomial

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `f` is a real polynomial in the coordinates `v i a` of the sample. -/
def IsPolyFn (f : (Fin m → Fin d → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin m × Fin d) ℝ,
    ∀ v, f v = MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P

namespace IsPolyFn

theorem const (c : ℝ) : IsPolyFn (fun _ : Fin m → Fin d → ℝ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

theorem coord (i : Fin m) (a : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => v i a) :=
  ⟨MvPolynomial.X (i, a), fun _ => by simp⟩

theorem add {f g : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v + g v) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun v => by simp [hP, hQ]⟩

theorem mul {f g : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (hg : IsPolyFn g) :
    IsPolyFn (fun v => f v * g v) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun v => by simp [hP, hQ]⟩

theorem smul {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (c : ℝ) :
    IsPolyFn (fun v => c * f v) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨MvPolynomial.C c * P, fun v => by simp [hP]⟩

theorem pow {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) (k : ℕ) :
    IsPolyFn (fun v => f v ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun v => by simp [hP]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (Fin m → Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) : IsPolyFn (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → (Fin m → Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsPolyFn (f i)) : IsPolyFn (fun v => ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : ℕ} {A : (Fin m → Fin d → ℝ) → Mat n}

/-- Entrywise-polynomial matrices are closed under powers. -/
theorem matrix_pow (hA : ∀ i j, IsPolyFn (fun v => A v i j)) (k : ℕ) (i j : Fin n) :
    IsPolyFn (fun v => (A v ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    exact const _
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact sum _ fun l _ => mul (ih i l) (hA l j)

/-- `v ↦ Tr A(v)^k` is polynomial when `A` is entrywise polynomial. -/
theorem trace_pow (hA : ∀ i j, IsPolyFn (fun v => A v i j)) (k : ℕ) :
    IsPolyFn (fun v => (A v ^ k).trace) := by
  simp only [Matrix.trace, Matrix.diag]
  exact sum _ fun i _ => matrix_pow hA k i i

end IsPolyFn

end EllipsoidFitting

end

/-! ## `poly_null` -/

section

/-!
# Zero sets of nonzero polynomials are null

The zero set of a nonzero real multivariate polynomial is null for any product of identical
atomless σ-finite measures on `ℝ`, e.g. Lebesgue measure or Gaussians (absent from Mathlib).
Proof route: induction on the number of variables via Fubini/Tonelli; a nonzero univariate
polynomial has finitely many roots.

The consequence `P(M singular) = 0` for `m ≤ d(d+1)/2` is in `random_matrix/dimension_count.lean`.

## Main statements

* `MvPolynomial.measure_pi_zeroSet_eq_zero`: the product `Measure.pi (fun _ => ν)` of a σ-finite
  measure `ν` on `ℝ` without atoms (`NullSingletonClass ν`), over any finite index type, gives
  the zero set measure `0`. It is applied to Gaussian samples in `random_matrix/dimension_count.lean`.

## Proof

For `n + 1` variables write `p` as a polynomial in the first variable with coefficients in
`MvPolynomial (Fin n) ℝ` (`MvPolynomial.finSuccEquiv`), split `ℝⁿ⁺¹ ≃ ℝ × ℝⁿ`
(`MeasurableEquiv.piFinSuccAbove`) and apply Tonelli (`Measure.prod_apply_symm`). Off the
zero set of the leading coefficient (null by induction) every slice is the root set of a
nonzero univariate polynomial, hence finite and null.
-/

open MeasureTheory

namespace MvPolynomial

/-- The zero set of a real polynomial is closed, hence measurable. -/
theorem measurableSet_zeroSet {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    MeasurableSet {x : ι → ℝ | eval x p = 0} :=
  (isClosed_eq (continuous_eval p) continuous_const).measurableSet

/-- The `Fin n` case of `measure_pi_zeroSet_eq_zero`, by induction on `n`. -/
private theorem pi_zeroSet_fin (ν : Measure ℝ) [SigmaFinite ν] [NullSingletonClass ν] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      Measure.pi (fun _ : Fin n => ν) {x | eval x p = 0} = 0
  | 0, p, hp => by
      have h0 : p.coeff 0 ≠ 0 := by
        intro h; apply hp; rw [eq_C_of_isEmpty p, h, map_zero]
      have : {x : Fin 0 → ℝ | eval x p = 0} = ∅ := by
        ext x
        rw [eq_C_of_isEmpty p]
        simp [h0]
      rw [this, measure_empty]
  | n + 1, p, hp => by
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he : MeasurePreserving e.symm (ν.prod (Measure.pi fun _ : Fin n => ν))
          (Measure.pi fun _ : Fin (n + 1) => ν) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm e
      set Q := finSuccEquiv ℝ n p with hQdef
      have hQ : Q ≠ 0 := by
        rw [hQdef, ne_eq, map_eq_zero_iff _ (finSuccEquiv ℝ n).injective]; exact hp
      have hq := pi_zeroSet_fin ν n Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ)
      have hslice : ∀ y : Fin n → ℝ, eval y Q.leadingCoeff ≠ 0 →
          ν ((fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | eval x p = 0})) = 0 := by
        intro y hy
        have hQy : Q.map (eval y) ≠ 0 := by
          intro h
          apply hy
          have := congrArg (fun r : Polynomial ℝ => r.coeff Q.natDegree) h
          simpa [Polynomial.coeff_map] using this
        refine Set.Finite.measure_zero ?_ ν
        refine (Polynomial.finite_setOfPred_isRoot hQy).subset ?_
        intro t ht
        have hcons : e.symm (t, y) = Fin.cons t y := by
          funext j
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_zero']
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcons, eval_eq_eval_mv_eval'] at ht
        exact ht
      have hae : (fun y => ν ((fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | eval x p = 0})))
          =ᵐ[Measure.pi fun _ : Fin n => ν] 0 := by
        have : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => ν), eval y Q.leadingCoeff ≠ 0 := by
          rw [ae_iff]; simpa using hq
        filter_upwards [this] with y hy using hslice y hy
      rw [← he.measure_preimage_equiv, Measure.prod_apply_symm
        ((measurableSet_zeroSet p).preimage e.symm.measurable), lintegral_congr_ae hae]
      simp

/-- The zero set of a nonzero real polynomial in finitely many variables is null for any
product of identical σ-finite atomless measures on `ℝ`.

Paper: M invertible w.h.p. (lem:M-inverse, Cor. "M invertible"). -/
theorem measure_pi_zeroSet_eq_zero {ι : Type*} [Fintype ι] (ν : Measure ℝ) [SigmaFinite ν]
    [NullSingletonClass ν] (p : MvPolynomial ι ℝ) (hp : p ≠ 0) :
    Measure.pi (fun _ : ι => ν) {x | eval x p = 0} = 0 := by
  let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => ν) f
  rw [← hmp.measure_preimage_equiv]
  have hpre : MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f ⁻¹' {x | eval x p = 0} =
      {y | eval y (rename f.symm p) = 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_rename]
    have : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) f) y = y ∘ f.symm := by
      funext i
      rw [MeasurableEquiv.coe_piCongrLeft, Function.comp_apply, ← f.apply_symm_apply i,
        Equiv.piCongrLeft_apply_apply, f.apply_symm_apply]
    rw [this]
  rw [hpre]
  refine pi_zeroSet_fin ν _ _ ?_
  rw [ne_eq, map_eq_zero_iff _ (rename_injective _ f.symm.injective)]
  exact hp

end MvPolynomial

end
