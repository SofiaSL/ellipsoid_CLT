import quantitative.localized_positive

/-!
# Three-term propagation and Chebyshev polynomials with a perturbed variance

`three_term_propagation` is the deterministic core of thm:SC-concate and
lem:semicircle-shape-concatenation: if `X₀ = 1`, `X₁ = K` and
`K X_{t+1} = X_{t+2} + X_t + E_{t+1}` in any real algebra, then
`X_t = P_t(K) − ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`, where `P_{t+2} = X P_{t+1} − P_t`
(so `P_t(x) = U_t(x/2)`).

Proper concatenation at variance `v` obeys the monic recurrence with backward
coefficient `v`. Its difference from the variance-one recurrence is a finite
convolution. On a sufficiently thin spectral edge this costs a polynomial in
the degree, allowing normalization of a retained expansion of variance near one.
-/

open Polynomial

namespace EllipsoidFitting.Quantitative

/-- The error sums obey the same three-term recurrence as the polynomials: with
`S_t = ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`, one has `S_{t+2} = K S_{t+1} − S_t + E_{t+1}`
(the inductive step of `three_term_propagation`; this is the bookkeeping in the proof of
lem:semicircle-shape-concatenation). Only associativity is used, so `R` may be noncommutative. -/
private theorem three_term_sum_step {R : Type*} [Ring R] [Algebra ℝ R] (K : R) (E : ℕ → R)
    (P : ℕ → ℝ[X]) (hP0 : P 0 = 1) (hP1 : P 1 = Polynomial.X)
    (hP : ∀ t, P (t + 2) = Polynomial.X * P (t + 1) - P t) (t : ℕ) :
    ∑ s ∈ Finset.Ico 1 (t + 1), aeval K (P (t + 1 - s)) * E s
      = K * ∑ s ∈ Finset.Ico 1 (t + 1), aeval K (P (t - s)) * E s
        - ∑ s ∈ Finset.Ico 1 t, aeval K (P (t - 1 - s)) * E s := by
  rcases t with _ | m
  · simp
  · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, Finset.mul_sum]
    have hterm : ∀ s ∈ Finset.Ico 1 (m + 1),
        aeval K (P (m + 1 + 1 - s)) * E s
          = K * (aeval K (P (m + 1 - s)) * E s) - aeval K (P (m + 1 - 1 - s)) * E s := by
      intro s hs
      have hs' : s ≤ m := by simp only [Finset.mem_Ico] at hs; omega
      have e2 : m + 1 + 1 - s = (m - s) + 2 := by omega
      have e1 : m + 1 - s = (m - s) + 1 := by omega
      have e0 : m + 1 - 1 - s = m - s := by omega
      rw [e2, e1, e0, hP (m - s), map_sub, map_mul, aeval_X, sub_mul, mul_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have e1 : m + 1 + 1 - (m + 1) = 1 := by omega
    have e0 : m + 1 - (m + 1) = 0 := by omega
    rw [e1, e0, hP0, hP1, aeval_X, map_one, one_mul]
    abel

/-- **Three-term propagation.** If `X₀ = 1`, `X₁ = K` and
`K X_{t+1} = X_{t+2} + X_t + E_{t+1}`, then `X_t = P_t(K) − ∑_{s ∈ [1, t)} P_{t−1−s}(K) E_s`
(the deterministic core of thm:SC-concate / lem:semicircle-shape-concatenation).

Paper: thm:SC-concate / lem:semicircle-shape-concatenation (algebraic core). -/
theorem three_term_propagation {R : Type*} [Ring R] [Algebra ℝ R] (K : R) (X E : ℕ → R)
    (P : ℕ → ℝ[X]) (hP0 : P 0 = 1) (hP1 : P 1 = Polynomial.X)
    (hP : ∀ t, P (t + 2) = Polynomial.X * P (t + 1) - P t)
    (hX0 : X 0 = 1) (hX1 : X 1 = K)
    (hrec : ∀ t, K * X (t + 1) = X (t + 2) + X t + E (t + 1)) (t : ℕ) :
    X t = aeval K (P t) - ∑ s ∈ Finset.Ico 1 t, aeval K (P (t - 1 - s)) * E s := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  match t, ih with
  | 0, _ => simp [hX0, hP0]
  | 1, _ => simp [hX1, hP1]
  | t + 2, ih =>
    have h1 := ih (t + 1) (by omega)
    have h0 := ih t (by omega)
    have hX2 : X (t + 2) = K * X (t + 1) - X t - E (t + 1) := by rw [hrec t]; abel
    have hidx : ∀ s, t + 2 - 1 - s = t + 1 - s := fun s => by omega
    have hidx' : ∀ s, t + 1 - 1 - s = t - s := fun s => by omega
    simp only [hidx]
    simp only [hidx'] at h1
    rw [hX2, h1, h0, Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1),
      three_term_sum_step K E P hP0 hP1 hP t, hP t, map_sub, map_mul, aeval_X,
      Nat.sub_self, hP0, map_one, one_mul, mul_sub]
    abel

/-- The monic semicircle polynomials for variance `v`.

Paper: thm:SC-concate / lem:semicircle-shape-concatenation (algebraic core). -/
noncomputable def varianceChebyshev (v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * varianceChebyshev v (n + 1) - C v * varianceChebyshev v n

@[simp] theorem varianceChebyshev_zero (v : ℝ) : varianceChebyshev v 0 = 1 := rfl
@[simp] theorem varianceChebyshev_one (v : ℝ) : varianceChebyshev v 1 = X := rfl

theorem varianceChebyshev_add_two (v : ℝ) (n : ℕ) :
    varianceChebyshev v (n + 2) =
      X * varianceChebyshev v (n + 1) - C v * varianceChebyshev v n := rfl

/-- Resolvent convolution: each variance error is propagated by the two
unperturbed recurrences, with no iterated triangle-inequality loss. -/
theorem varianceChebyshev_sub (v : ℝ) (n : ℕ) :
    varianceChebyshev v (n + 2) - varianceChebyshev 1 (n + 2) =
      C (1 - v) * ∑ k ∈ Finset.range (n + 1),
        varianceChebyshev v k * varianceChebyshev 1 (n - k) := by
  have h := three_term_propagation (X : ℝ[X]) (varianceChebyshev v)
    (fun s => C (v - 1) * varianceChebyshev v (s - 1)) (varianceChebyshev 1)
    (varianceChebyshev_zero 1) (varianceChebyshev_one 1)
    (fun t => by simp [varianceChebyshev_add_two])
    (varianceChebyshev_zero v) (varianceChebyshev_one v)
    (fun t => by simp only [varianceChebyshev_add_two, Nat.add_sub_cancel,
      map_sub, map_one]; ring) (n + 2)
  simp only [aeval_X_left_apply] at h
  rw [Finset.sum_Ico_eq_sum_range] at h
  simp only [show n + 2 - 1 = n + 1 by omega] at h
  have hsum : (∑ k ∈ Finset.range (n + 1),
      varianceChebyshev 1 (n + 1 - (1 + k)) *
        (C (v - 1) * varianceChebyshev v (1 + k - 1))) =
      C (v - 1) * ∑ k ∈ Finset.range (n + 1),
        varianceChebyshev v k * varianceChebyshev 1 (n - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n + 1 - (1 + k) = n - k by omega,
      show 1 + k - 1 = k by omega]
    ring
  rw [hsum] at h
  rw [h]
  simp only [map_sub, map_one]
  ring

private theorem varianceChebyshev_eval_aux (v s x ξ : ℝ)
    (hs : s ^ 2 = v) (hx : x = 2 * s * ξ) (n : ℕ) :
    (varianceChebyshev v n).eval x = s ^ n * (Chebyshev.U ℝ n).eval ξ := by
  subst v
  subst x
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Chebyshev.U_zero]
    | 1, _ => simp [Chebyshev.U_one]; ring
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      rw [varianceChebyshev_add_two]
      simp only [eval_sub, eval_mul, eval_X, eval_C, h1, h0, e1, e2,
        Chebyshev.U_add_two, eval_ofNat]
      ring

theorem varianceChebyshev_eval (v : ℝ) (hv : 0 < v) (n : ℕ) (x : ℝ) :
    (varianceChebyshev v n).eval x =
      Real.sqrt v ^ n * (Chebyshev.U ℝ n).eval (x / (2 * Real.sqrt v)) := by
  apply varianceChebyshev_eval_aux v _ _ _ (Real.sq_sqrt hv.le)
  have hs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp

/-- Exact normalization of the variance-`v` recurrence to variance one, as a
polynomial identity (hence also valid under matrix evaluation). -/
theorem varianceChebyshev_normalize (v : ℝ) (hv : 0 < v) (n : ℕ) :
    varianceChebyshev v n = C (Real.sqrt v ^ n) *
      (varianceChebyshev 1 n).comp (C ((Real.sqrt v)⁻¹) * X) := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  rw [varianceChebyshev_eval v hv, varianceChebyshev_eval 1 (by norm_num)]
  simp only [Real.sqrt_one, one_pow, one_mul, mul_one]
  congr 2
  ring

/-- The concrete kernel bound, including spectral thickening. -/
theorem abs_varianceChebyshev_eval_le (v : ℝ) (hv : 0 < v) (n : ℕ)
    {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ 2 * Real.sqrt v * R) :
    |(varianceChebyshev v n).eval x| ≤
      (n + 1) * (Real.sqrt v * chebRatio R) ^ n := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hξ : |x / (2 * Real.sqrt v)| ≤ R := by
    rw [abs_div, abs_of_pos (show 0 < 2 * Real.sqrt v by positivity),
      div_le_iff₀ (show 0 < 2 * Real.sqrt v by positivity)]
    nlinarith [hx]
  rw [varianceChebyshev_eval v hv, abs_mul,
    abs_of_nonneg (pow_nonneg hs.le n)]
  calc
    _ ≤ Real.sqrt v ^ n * ((n + 1) * chebRatio R ^ n) :=
      mul_le_mul_of_nonneg_left (abs_chebyshevU_eval_le_chebRatio n hR hξ)
        (pow_nonneg hs.le n)
    _ = _ := by rw [mul_pow]; ring

/-- A cubic degree loss for the difference, under common kernel bounds. -/
theorem abs_varianceChebyshev_sub_le_of_kernel (v x R : ℝ) (n : ℕ)
    (hR : 1 ≤ R)
    (hv : ∀ k ≤ n, |(varianceChebyshev v k).eval x| ≤ (k + 1) * R ^ k)
    (h1 : ∀ k ≤ n, |(varianceChebyshev 1 k).eval x| ≤ (k + 1) * R ^ k) :
    |(varianceChebyshev v n).eval x - (varianceChebyshev 1 n).eval x| ≤
      |1 - v| * (n + 1) ^ 3 * R ^ n := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  match n with
  | 0 => simp
  | 1 => simp; positivity
  | n + 2 =>
    have hid := congrArg (fun p : ℝ[X] => p.eval x) (varianceChebyshev_sub v n)
    simp only [eval_sub, eval_mul, eval_C, eval_finsetSum] at hid
    rw [hid, abs_mul]
    have hsum : |∑ k ∈ Finset.range (n + 1),
        (varianceChebyshev v k).eval x * (varianceChebyshev 1 (n - k)).eval x| ≤
        (n + 1 : ℝ) ^ 3 * R ^ n := by
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 1),
            |(varianceChebyshev v k).eval x * (varianceChebyshev 1 (n - k)).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), (n + 1 : ℝ) ^ 2 * R ^ n := by
          apply Finset.sum_le_sum
          intro k hk
          have hkN : k ≤ n := by have := Finset.mem_range.mp hk; omega
          have hkR : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hkN 1
          have hkR' : ((n - k : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1
          rw [abs_mul]
          calc
            _ ≤ ((k + 1) * R ^ k) * (((n - k : ℕ) + 1) * R ^ (n - k)) :=
              mul_le_mul (hv k (by omega)) (h1 (n - k) (by omega))
                (abs_nonneg _) (by positivity)
            _ = ((k + 1) * ((n - k : ℕ) + 1)) * R ^ n := by
              calc
                _ = ((k + 1) * ((n - k : ℕ) + 1)) * (R ^ k * R ^ (n - k)) := by ring
                _ = _ := ?_
              rw [← pow_add, Nat.add_sub_of_le hkN]
            _ ≤ _ := by gcongr; nlinarith
        _ = _ := by simp; ring
    calc
      _ ≤ |1 - v| * ((n + 1 : ℝ) ^ 3 * R ^ n) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ ≤ _ := by
        have hp := pow_le_pow_right₀ hR (show n ≤ n + 2 by omega)
        rw [mul_assoc |1 - v|]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3)
          hp (by positivity) (by positivity)

/-- Actual kernel bounds on the common spectral interval when `v ≤ 1`. -/
theorem abs_varianceChebyshev_sub_le (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (n : ℕ) {R x : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ 2 * Real.sqrt v * R) :
    |(varianceChebyshev v n).eval x - (varianceChebyshev 1 n).eval x| ≤
      |1 - v| * (n + 1) ^ 3 * chebRatio R ^ n := by
  have hs1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv1
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hρ0 : 0 ≤ chebRatio R := zero_le_one.trans (one_le_chebRatio hR)
  apply abs_varianceChebyshev_sub_le_of_kernel v x (chebRatio R) n (one_le_chebRatio hR)
  · intro k hk
    apply (abs_varianceChebyshev_eval_le v hv k hR hx).trans
    gcongr
    exact mul_le_of_le_one_left hρ0 hs1
  · intro k hk
    have hx1 : |x| ≤ 2 * Real.sqrt 1 * R := by
      simp only [Real.sqrt_one]
      exact hx.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hR0])
    simpa using abs_varianceChebyshev_eval_le 1 (by norm_num) k hR hx1

/-- A spectral interval of width `ε` remains within a controlled thickening
of the variance-`v` interval, when its variance deficit is at most `ε`. -/
theorem near_unit_spectral_interval {v ε x : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (hv : 1 - ε ≤ v) (hv1 : v ≤ 1) (hx : |x| ≤ 2 + ε) :
    |x| ≤ 2 * Real.sqrt v * (1 + 4 * ε) := by
  have hv0 : 0 ≤ v := by linarith
  have hs0 := Real.sqrt_nonneg v
  have hs2 := Real.sq_sqrt hv0
  have hs1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.mpr hv1
  have hsv : v ≤ Real.sqrt v := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right (hv.trans hsv)
    (show 0 ≤ 1 + 4 * ε by positivity)
  have hεsq : ε ^ 2 ≤ ε / 8 := by nlinarith
  nlinarith

/-- A concrete near-unit variance estimate. The exponential depends only on
degree times the square root of the edge width, not on the degree alone. -/
theorem abs_varianceChebyshev_sub_le_exp (v : ℝ) (n : ℕ) {ε x : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hv : 1 - ε ≤ v) (hv1 : v ≤ 1)
    (hx : |x| ≤ 2 + ε) :
    |(varianceChebyshev v n).eval x - (varianceChebyshev 1 n).eval x| ≤
      |1 - v| * (n + 1) ^ 3 * Real.exp (6 * n * Real.sqrt ε) := by
  have h := abs_varianceChebyshev_sub_le v (by linarith) hv1 n
    (show 1 ≤ 1 + 4 * ε by linarith) (near_unit_spectral_interval hε hε1 hv hv1 hx)
  have hp := chebRatio_edge_pow_le_exp (show 0 ≤ 8 * ε by positivity)
    (show 8 * ε ≤ 1 by linarith) n
  have hsqrt : Real.sqrt (8 * ε) ≤ 3 * Real.sqrt ε := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hε]
  have he : chebRatio (1 + 4 * ε) ^ n ≤ Real.exp (6 * n * Real.sqrt ε) := by
    calc
      _ = chebRatio (1 + (8 * ε) / 2) ^ n := by congr 2; ring
      _ ≤ Real.exp (2 * n * Real.sqrt (8 * ε)) := hp
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ n by positivity])
  exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- On a degree-dependent edge `n² ε ≤ 1`, the entire kernel comparison
has a cubic degree loss and an absolute constant. -/
theorem abs_varianceChebyshev_sub_le_cubic (v : ℝ) (n : ℕ) {ε x : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hv : 1 - ε ≤ v) (hv1 : v ≤ 1)
    (hx : |x| ≤ 2 + ε) (hscale : (n : ℝ) ^ 2 * ε ≤ 1) :
    |(varianceChebyshev v n).eval x - (varianceChebyshev 1 n).eval x| ≤
      Real.exp 6 * |1 - v| * (n + 1) ^ 3 := by
  have hs : (n : ℝ) * Real.sqrt ε ≤ 1 := by
    have hsq : ((n : ℝ) * Real.sqrt ε) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hε]
      exact hscale
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg ε)]
  calc
    _ ≤ |1 - v| * (n + 1) ^ 3 * Real.exp (6 * n * Real.sqrt ε) :=
      abs_varianceChebyshev_sub_le_exp v n hε hε1 hv hv1 hx
    _ ≤ |1 - v| * (n + 1) ^ 3 * Real.exp 6 := by
      gcongr
      nlinarith
    _ = _ := by ring

/-- The full finite polynomial comparison has a fourth-power degree loss.
The coefficient bound is the ordinary Chebyshev coefficient bound.

Paper: Quantitative-sharpening note §6: leading variance and normalization. -/
theorem abs_sum_varianceChebyshev_sub_le (b : ℕ → ℝ) (D : ℕ) (v : ℝ) {B ε x : ℝ}
    (hB : 0 ≤ B) (hb : ∀ j ≤ D, |b j| ≤ B)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (hv : 1 - ε ≤ v) (hv1 : v ≤ 1)
    (hx : |x| ≤ 2 + ε) (hscale : (D : ℝ) ^ 2 * ε ≤ 1) :
    |(∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev v j).eval x) -
      (∑ j ∈ Finset.range (D + 1), b j * (varianceChebyshev 1 j).eval x)| ≤
      Real.exp 6 * B * |1 - v| * (D + 1) ^ 4 := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range (D + 1),
        |b j * (varianceChebyshev v j).eval x - b j * (varianceChebyshev 1 j).eval x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (D + 1),
        B * (Real.exp 6 * |1 - v| * (D + 1) ^ 3) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjD : j ≤ D := by have := Finset.mem_range.mp hj; omega
      have hjR : (j : ℝ) ≤ D := by exact_mod_cast hjD
      have hjscale : (j : ℝ) ^ 2 * ε ≤ 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hjR 2) hε).trans hscale
      rw [← mul_sub, abs_mul]
      calc
        _ ≤ B * (Real.exp 6 * |1 - v| * (j + 1) ^ 3) :=
          mul_le_mul (hb j hjD) (abs_varianceChebyshev_sub_le_cubic v j hε hε1 hv hv1 hx hjscale)
            (abs_nonneg _) hB
        _ ≤ _ := by gcongr
    _ = _ := by simp; ring

end EllipsoidFitting.Quantitative
