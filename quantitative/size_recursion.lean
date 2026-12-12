import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Size recursion

This module collects the following parts, each in its own section:

- `branching`: Scalar total-size truncation
- `size_recursion`: Exact size-truncated branching recursion
-/

/-! ## `branching` -/

section

/-!
# Scalar total-size truncation

This file formalizes the scalar mechanism of Section 5 of
`ellipsoid_fitting_quantitative_sharpening.pdf`. Offspring masses are finite,
nonnegative and normalized. `totalProgenyPolynomial` records the coefficient
mass of finite ordered derivation trees, with one unit of size for every node.
The weighted generating-function barrier gives a depth-independent tail bound.
The barrier is derived from a strict first-moment bound and a quantitative
second-moment bound, rather than assumed to hold for a branching process.

These are scalar coefficient statements. Their identification with concrete graph
shapes and the first-exit cancellation are carried out in `graph/tree_mass.lean`,
`graph/first_exit.lean` and `graph/uniform_cutoff.lean`.
-/

open scoped BigOperators

namespace EllipsoidFitting.Quantitative

/-- A finite probability distribution on offspring counts `0, ..., degree`.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
structure OffspringLaw (degree : ℕ) where
  mass : Fin (degree + 1) → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : ∑ j, mass j = 1

namespace OffspringLaw

/-- Squared coefficients normalized by their nonlinear variance mass, as in (16).
The constant coefficient is the zero-offspring mass; setting the linear entry
of `b` to zero excludes one-child nodes. -/
noncomputable def ofSquaredCoefficients {d : ℕ} (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) : OffspringLaw d where
  mass j := b j ^ 2 / ∑ k, b k ^ 2
  nonneg j := div_nonneg (sq_nonneg _) hA.le
  total := by rw [← Finset.sum_div]; exact div_self hA.ne'

variable {d : ℕ} (p : OffspringLaw d)

/-- Probability generating function of the offspring count. -/
noncomputable def pgf (x : ℝ) : ℝ := ∑ j, p.mass j * x ^ (j : ℕ)

/-- Expected offspring count. -/
noncomputable def mean : ℝ := ∑ j, p.mass j * (j : ℝ)

/-- Second moment, not centered variance. -/
noncomputable def secondMoment : ℝ := ∑ j, p.mass j * (j : ℝ) ^ 2

@[simp] theorem pgf_one : p.pgf 1 = 1 := by simp [pgf, p.total]

theorem pgf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.pgf x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j) (pow_nonneg hx _)

theorem mean_nonneg : 0 ≤ p.mean :=
  Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j) (Nat.cast_nonneg _)

theorem secondMoment_nonneg : 0 ≤ p.secondMoment :=
  Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j) (sq_nonneg _)

theorem pgf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p.pgf x ≤ p.pgf y := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (p.nonneg j)

/-- The offspring mean is exactly the normalized weighted squared mass. -/
theorem mean_ofSquaredCoefficients (b : Fin (d + 1) → ℝ)
    (hA : 0 < ∑ j, b j ^ 2) :
    (ofSquaredCoefficients b hA).mean = (∑ j : Fin (d + 1), (j : ℝ) * b j ^ 2) / ∑ j, b j ^ 2 := by
  simp only [mean, ofSquaredCoefficients, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Bernoulli's inequality in the form needed for the extinction recursion. -/
theorem one_sub_pow_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : x ^ n ≤ 1 := pow_le_one₀ hx hx1
    have hprod := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx1)
    rw [pow_succ]
    push_cast
    nlinarith

/-- The scalar extinction map contracts distance to one by the offspring mean. -/
theorem extinction_contraction {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - p.pgf x ≤ p.mean * (1 - x) := by
  calc
    1 - p.pgf x = ∑ j, p.mass j * (1 - x ^ (j : ℕ)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, p.total, pgf]
    _ ≤ ∑ j, p.mass j * ((j : ℝ) * (1 - x)) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (one_sub_pow_le x hx hx1 _) (p.nonneg j)
    _ = p.mean * (1 - x) := by simp [mean, Finset.sum_mul, mul_assoc]

/-- An elementary Taylor bound that only costs the second moment. -/
theorem pow_one_add_le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ n ≤ 1 + (n : ℝ) * t + (n : ℝ) ^ 2 * t ^ 2 * (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 0 ≤ 1 + t := by linarith
    have hp : 1 ≤ (1 + t) ^ (n + 1) := one_le_pow₀ (by linarith)
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right ih hx
    have hrem : (n : ℝ) * t ^ 2 ≤ (2 * (n : ℝ) + 1) * t ^ 2 * (1 + t) ^ (n + 1) := by
      calc
        (n : ℝ) * t ^ 2 ≤ (2 * (n : ℝ) + 1) * t ^ 2 := by nlinarith [sq_nonneg t]
        _ ≤ (2 * (n : ℝ) + 1) * t ^ 2 * (1 + t) ^ (n + 1) := by
          exact le_mul_of_one_le_right (by positivity) hp
    push_cast
    rw [pow_succ (1 + t) n] at hrem ⊢
    nlinarith [hrem]

/-- Finite-support analogue of the Bennett/Taylor estimate used in Lemma 5.2. -/
theorem pgf_one_add_le (t : ℝ) (ht : 0 ≤ t) :
    p.pgf (1 + t) ≤ 1 + p.mean * t + p.secondMoment * t ^ 2 * (1 + t) ^ d := by
  calc
    p.pgf (1 + t) ≤ ∑ j, p.mass j *
        (1 + (j : ℝ) * t + (j : ℝ) ^ 2 * t ^ 2 * (1 + t) ^ d) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
      calc
        (1 + t) ^ (j : ℕ) ≤ 1 + (j : ℝ) * t +
            (j : ℝ) ^ 2 * t ^ 2 * (1 + t) ^ (j : ℕ) := pow_one_add_le t ht _
        _ ≤ 1 + (j : ℝ) * t + (j : ℝ) ^ 2 * t ^ 2 * (1 + t) ^ d := by
          gcongr
          · linarith
          · exact Nat.le_of_lt_succ j.isLt
    _ = 1 + p.mean * t + p.secondMoment * t ^ 2 * (1 + t) ^ d := by
      simp only [mean, secondMoment, Finset.sum_mul]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_one, ← mul_assoc]
      rw [p.total]

/-- A usable weighted-PGF barrier from subcriticality and the second moment.
For degree `O(K)` one can take `t` proportional to `log K / K`; the last
hypothesis is the explicit small remainder that must be checked.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem barrier_of_moments {ρ t : ℝ} (hmean : p.mean ≤ ρ) (hρ : ρ < 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsecond : p.secondMoment * t * (1 + t) ^ d ≤ (1 - ρ) / 2) :
    (1 + (1 - ρ) * t / 4) * p.pgf (1 + t) ≤ 1 + t := by
  have hρ0 : 0 ≤ ρ := p.mean_nonneg.trans hmean
  have hδ : 0 ≤ 1 - ρ := by linarith
  have he := p.pgf_one_add_le t ht
  have hm := mul_le_mul_of_nonneg_right hmean ht
  have hs := mul_le_mul_of_nonneg_right hsecond ht
  have hb : p.pgf (1 + t) ≤ 1 + t - (1 - ρ) * t / 2 := by nlinarith
  have htwo : p.pgf (1 + t) ≤ 2 := by nlinarith [mul_nonneg hδ ht]
  have hprod := mul_le_mul_of_nonneg_left htwo (show 0 ≤ (1 - ρ) * t / 4 by positivity)
  nlinarith

end OffspringLaw

/-- Nonnegative coefficients let a generating function control coefficient tails. -/
def NonnegativeCoefficients (q : Polynomial ℝ) : Prop := ∀ n, 0 ≤ q.coeff n

namespace NonnegativeCoefficients

variable {q r : Polynomial ℝ}

theorem zero : NonnegativeCoefficients (0 : Polynomial ℝ) := by intro n; simp

theorem one : NonnegativeCoefficients (1 : Polynomial ℝ) := by
  intro n
  simp only [Polynomial.coeff_one]
  split_ifs <;> norm_num

theorem C {c : ℝ} (hc : 0 ≤ c) : NonnegativeCoefficients (Polynomial.C c) := by
  intro n
  simp only [Polynomial.coeff_C]
  split_ifs <;> positivity

theorem X : NonnegativeCoefficients (Polynomial.X : Polynomial ℝ) := by
  intro n
  simp only [Polynomial.coeff_X]
  split_ifs <;> norm_num

theorem mul (hq : NonnegativeCoefficients q) (hr : NonnegativeCoefficients r) :
    NonnegativeCoefficients (q * r) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i.1) (hr i.2)

theorem pow (hq : NonnegativeCoefficients q) (n : ℕ) : NonnegativeCoefficients (q ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using mul ih hq

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, NonnegativeCoefficients (f i)) : NonnegativeCoefficients (∑ i ∈ s, f i) := by
  intro n
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi n

theorem eval_nonneg (hq : NonnegativeCoefficients q) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ q.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (hq n) (pow_nonneg hx _)

/-- Substituting a nonnegative cost marker preserves nonnegative coefficients. -/
theorem comp (hq : NonnegativeCoefficients q) (hr : NonnegativeCoefficients r) :
    NonnegativeCoefficients (q.comp r) := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  apply sum
  intro n _
  exact mul (C (hq n)) (hr.pow n)

/-- Markov's inequality directly on finite nonnegative coefficient mass. -/
theorem tail_le (hq : NonnegativeCoefficients q) {s R : ℝ} (hs : 1 ≤ s)
    (heval : q.eval s ≤ R) (B : ℕ) :
    (∑ n ∈ q.support.filter (fun n => B ≤ n), q.coeff n) ≤ R / s ^ B := by
  have hs0 : 0 < s := by linarith
  apply (le_div_iff₀ (pow_pos hs0 _)).2
  calc
    (∑ n ∈ q.support.filter (fun n => B ≤ n), q.coeff n) * s ^ B =
        ∑ n ∈ q.support.filter (fun n => B ≤ n), q.coeff n * s ^ B := by
      rw [Finset.sum_mul]
    _ ≤ ∑ n ∈ q.support.filter (fun n => B ≤ n), q.coeff n * s ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hs (Finset.mem_filter.mp hn).2) (hq n)
    _ ≤ ∑ n ∈ q.support, q.coeff n * s ^ n := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ =>
        mul_nonneg (hq n) (pow_nonneg hs0.le _))
    _ = q.eval s := by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ ≤ R := heval

end NonnegativeCoefficients

namespace OffspringLaw

variable {d : ℕ} (p : OffspringLaw d)

/-- `n` rounds of the size-marked recursion `T(z) = z φ(T(z))`, starting at zero.
The coefficient of `z^k` is the mass of trees of size `k` and height at most `n`.
Every iteration adds the root, so the marker counts total size, not depth.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
noncomputable def totalProgenyPolynomial : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => Polynomial.X * ∑ j, Polynomial.C (p.mass j) *
      totalProgenyPolynomial n ^ (j : ℕ)

theorem totalProgeny_nonnegative (n : ℕ) :
    NonnegativeCoefficients (p.totalProgenyPolynomial n) := by
  induction n with
  | zero => exact NonnegativeCoefficients.zero
  | succ n ih =>
    apply NonnegativeCoefficients.mul NonnegativeCoefficients.X
    apply NonnegativeCoefficients.sum
    intro j _
    exact NonnegativeCoefficients.mul (NonnegativeCoefficients.C (p.nonneg j)) (ih.pow _)

@[simp] theorem totalProgeny_eval_zero (s : ℝ) : (p.totalProgenyPolynomial 0).eval s = 0 := by
  simp [totalProgenyPolynomial]

@[simp] theorem totalProgeny_eval_succ (n : ℕ) (s : ℝ) :
    (p.totalProgenyPolynomial (n + 1)).eval s = s * p.pgf ((p.totalProgenyPolynomial n).eval s) := by
  simp [totalProgenyPolynomial, pgf, Polynomial.eval_finsetSum]

/-- A PGF supersolution bounds every finite-depth size generating function. -/
theorem totalProgeny_eval_le {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hbarrier : s * p.pgf R ≤ R) (n : ℕ) : (p.totalProgenyPolynomial n).eval s ≤ R := by
  induction n with
  | zero => simpa using hR
  | succ n ih =>
    rw [totalProgeny_eval_succ]
    exact (mul_le_mul_of_nonneg_left (p.pgf_mono
      ((p.totalProgeny_nonnegative n).eval_nonneg hs) ih) hs).trans hbarrier

/-- An explicit logarithmic lower bound, avoiding asymptotic notation. -/
theorem half_le_log_one_add {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
  rw [heq] at h
  apply le_trans _ h
  apply (le_div_iff₀ hpos).2
  nlinarith

/-- The power in the moment remainder grows only as `sqrt K` at the logarithmic
choice of `t`, even when the maximum offspring count grows linearly in `K`. -/
theorem logarithmic_power_le {c K : ℝ} (hc : 0 < c) (hK : 2 ≤ K)
    (hd : (d : ℝ) ≤ c * K) :
    (1 + Real.log K / (2 * c * K)) ^ d ≤ K ^ (1 / 2 : ℝ) := by
  have hK0 : 0 < K := by linarith
  have ht : 0 ≤ Real.log K / (2 * c * K) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hexp : 1 + Real.log K / (2 * c * K) ≤ Real.exp (Real.log K / (2 * c * K)) := by
    simpa [add_comm] using Real.add_one_le_exp (Real.log K / (2 * c * K))
  have hprod : (d : ℝ) * (Real.log K / (2 * c * K)) ≤ Real.log K / 2 := by
    calc
      (d : ℝ) * (Real.log K / (2 * c * K)) ≤ c * K * (Real.log K / (2 * c * K)) :=
        mul_le_mul_of_nonneg_right hd ht
      _ = Real.log K / 2 := by field_simp
  calc
    (1 + Real.log K / (2 * c * K)) ^ d ≤ Real.exp (Real.log K / (2 * c * K)) ^ d :=
      pow_le_pow_left₀ (by linarith) hexp d
    _ = Real.exp ((d : ℝ) * (Real.log K / (2 * c * K))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log K / 2) := Real.exp_le_exp.mpr hprod
    _ = K ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hK0]; congr 1; ring

/-- The second-moment remainder tends to zero uniformly for linearly bounded
support and uniformly bounded second moment. -/
theorem eventually_logarithmic_moment_condition {ρ c V : ℝ}
    (hρ : ρ < 1) (hc : 1 ≤ c) (hV : 0 ≤ V) :
    ∀ᶠ K : ℝ in Filter.atTop, 2 ≤ K ∧ Real.log K / (2 * c * K) ≤ 1 ∧
      ∀ (d : ℕ) (p : OffspringLaw d), (d : ℝ) ≤ c * K → p.secondMoment ≤ V →
        p.secondMoment * (Real.log K / (2 * c * K)) *
          (1 + Real.log K / (2 * c * K)) ^ d ≤ (1 - ρ) / 2 := by
  have hc0 : 0 < c := by linarith
  have hlim : Filter.Tendsto
      (fun K : ℝ => (V / (2 * c)) * (Real.log K / K ^ (1 / 2 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul
      (V / (2 * c))
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    hlim.eventually_le_const (by linarith : (0 : ℝ) < (1 - ρ) / 2)] with K hK hsmall
  have hK0 : 0 < K := by linarith
  have ht : 0 ≤ Real.log K / (2 * c * K) :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  refine ⟨hK, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 2 * c * K)).2
    have hlog := Real.log_le_self hK0.le
    nlinarith
  · intro d p hd hmoment
    have hp := logarithmic_power_le hc0 hK hd
    have hz0 : 0 < K ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hK0 _
    have hzsq : (K ^ (1 / 2 : ℝ)) ^ 2 = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      norm_num
    have hcancel : K ^ (1 / 2 : ℝ) / K = 1 / K ^ (1 / 2 : ℝ) := by
      apply (div_eq_div_iff hK0.ne' hz0.ne').2
      simpa [pow_two] using hzsq
    calc
      p.secondMoment * (Real.log K / (2 * c * K)) *
          (1 + Real.log K / (2 * c * K)) ^ d ≤
          V * (Real.log K / (2 * c * K)) * K ^ (1 / 2 : ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hmoment ht) hp
          (pow_nonneg (by linarith) _) (mul_nonneg hV ht)
      _ = (V / (2 * c)) * (Real.log K / K ^ (1 / 2 : ℝ)) := by
        calc
          V * (Real.log K / (2 * c * K)) * K ^ (1 / 2 : ℝ) =
              (V / (2 * c)) * Real.log K * (K ^ (1 / 2 : ℝ) / K) := by ring
          _ = _ := by rw [hcancel]; ring
      _ ≤ (1 - ρ) / 2 := hsmall

/-- Replace each vertex marker by the polynomial describing its decorated cost.
For MP paths the exponent is one plus the path length; finite path truncations
can be substituted without imposing separate worst-case path-length costs. -/
noncomputable def decoratedProgenyPolynomial (cost : Polynomial ℝ) (n : ℕ) : Polynomial ℝ :=
  (p.totalProgenyPolynomial n).comp cost

/-- The scalar decorated-cost tail from a combined offspring/cost barrier.
This is a substitution identity for coefficient mass, independent of graph
shape cancellations. -/
theorem decoratedProgeny_tail_le (cost : Polynomial ℝ) (hc : NonnegativeCoefficients cost)
    {s R : ℝ} (hs : 1 ≤ s) (hR : 0 ≤ R)
    (hbarrier : cost.eval s * p.pgf R ≤ R) (n B : ℕ) :
    (∑ k ∈ (p.decoratedProgenyPolynomial cost n).support.filter (fun k => B ≤ k),
      (p.decoratedProgenyPolynomial cost n).coeff k) ≤ R / s ^ B := by
  apply ((p.totalProgeny_nonnegative n).comp hc).tail_le hs
  rw [Polynomial.eval_comp]
  exact p.totalProgeny_eval_le (hc.eval_nonneg (by linarith)) hR hbarrier n

/-- A uniformly bounded cost-generating function retains the same total-size
barrier; this is the analytic input for geometric MP path decorations.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem decoratedProgeny_tail_of_moments (cost : Polynomial ℝ)
    (hc : NonnegativeCoefficients cost) {ρ t s : ℝ}
    (hmean : p.mean ≤ ρ) (hρ : ρ < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hsecond : p.secondMoment * t * (1 + t) ^ d ≤ (1 - ρ) / 2)
    (hs : 1 ≤ s) (hcost : cost.eval s ≤ 1 + (1 - ρ) * t / 4) (n B : ℕ) :
    (∑ k ∈ (p.decoratedProgenyPolynomial cost n).support.filter (fun k => B ≤ k),
      (p.decoratedProgenyPolynomial cost n).coeff k) ≤ (1 + t) / s ^ B := by
  apply p.decoratedProgeny_tail_le cost hc hs (by linarith)
  exact (mul_le_mul_of_nonneg_right hcost (p.pgf_nonneg (by linarith))).trans
    (p.barrier_of_moments hmean hρ ht ht1 hsecond)

end OffspringLaw

end EllipsoidFitting.Quantitative

end

/-! ## `size_recursion` -/

section

/-!
# Exact size-truncated branching recursion

`sizeStep` is one decorated branching step (`decoratedProgeny_succ`).
`sizeTruncate S` keeps the coefficients of total size `0,…,S`, and `retainedSizePolynomial`
applies it to the decorated progeny polynomial of height `S+1`. The removed mass is exactly
the coefficient tail (`sizeTruncate_mass_complement`), and the retained-mass deficit splits
into depth, path-truncation and total-size losses (`retainedSize_mass_defect`). The
graph-matrix interpretation is in `graph/tree_mass.lean`.
-/

open Polynomial

namespace EllipsoidFitting.Quantitative.OffspringLaw

variable {d : ℕ} (p : OffspringLaw d)

/-- One decorated branching step, with `cost` marking the root's decorated size. -/
noncomputable def sizeStep (cost f : ℝ[X]) : ℝ[X] :=
  cost * ∑ j, C (p.mass j) * f ^ (j : ℕ)

theorem decoratedProgeny_succ (cost : ℝ[X]) (n : ℕ) :
    p.decoratedProgenyPolynomial cost (n + 1) =
      p.sizeStep cost (p.decoratedProgenyPolynomial cost n) := by
  simp [decoratedProgenyPolynomial, totalProgenyPolynomial, sizeStep,
    Polynomial.sum_comp]

/-- Retain exactly sizes `0,...,S`. -/
noncomputable def sizeTruncate (S : ℕ) (f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (S + 1), monomial k (f.coeff k)

@[simp] theorem coeff_sizeTruncate (S k : ℕ) (f : ℝ[X]) :
    (sizeTruncate S f).coeff k = if k ≤ S then f.coeff k else 0 := by
  simp [sizeTruncate, Finsupp.single_apply, Finset.mem_range, Nat.lt_succ_iff]

/-- Finite construction of the hereditary retained size distribution. -/
noncomputable def retainedSizePolynomial (cost : ℝ[X]) (S : ℕ) : ℝ[X] :=
  sizeTruncate S (p.decoratedProgenyPolynomial cost (S + 1))

/-- Total mass removed by a size cutoff is exactly the coefficient tail. -/
theorem sizeTruncate_mass_complement (S : ℕ) (f : ℝ[X]) :
    f.eval 1 - (sizeTruncate S f).eval 1 =
      ∑ k ∈ f.support.filter (fun k => S + 1 ≤ k), f.coeff k := by
  have htrunc : (sizeTruncate S f).eval 1 =
      ∑ k ∈ f.support.filter (fun k => k ≤ S), f.coeff k := by
    simp only [sizeTruncate, eval_finsetSum, eval_monomial, one_pow, mul_one]
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
    · intro k hk hnot
      have hkle : k ≤ S := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hns : k ∉ f.support := by simpa [Finset.mem_filter, hkle] using hnot
      exact notMem_support_iff.mp hns
  have hsum := Finset.sum_filter_add_sum_filter_not f.support (fun k => k ≤ S) f.coeff
  simp only [not_le, Nat.lt_iff_add_one_le] at hsum
  have heval : f.eval 1 = ∑ k ∈ f.support, f.coeff k := by
    simp [eval_eq_sum, Polynomial.sum_def]
  rw [htrunc, heval]
  linarith

/-- The loss from truncating vertex decorations is amplified by at most the
subcritical expected total progeny. The depth error remains exponentially small. -/
theorem totalProgeny_mass_defect {ρ s : ℝ} (hmean : p.mean ≤ ρ) (hρ : ρ < 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    1 - (p.totalProgenyPolynomial n).eval s ≤ ρ ^ n + (1 - s) / (1 - ρ) := by
  have hρ0 : 0 ≤ ρ := p.mean_nonneg.trans hmean
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ
  have herr : 0 ≤ (1 - s) / (1 - ρ) := div_nonneg (sub_nonneg.mpr hs1) hden.le
  have hmass (k : ℕ) : (p.totalProgenyPolynomial k).eval s ≤ 1 :=
    p.totalProgeny_eval_le hs zero_le_one (by simpa using hs1) k
  induction n with
  | zero => simpa using herr
  | succ n ih =>
    have hpos := (p.totalProgeny_nonnegative n).eval_nonneg hs
    have htop := hmass n
    have hc := p.extinction_contraction hpos htop
    have hm : 1 - p.pgf ((p.totalProgenyPolynomial n).eval s) ≤
        ρ * (1 - (p.totalProgenyPolynomial n).eval s) :=
      hc.trans (mul_le_mul_of_nonneg_right hmean (sub_nonneg.mpr htop))
    have hpgf := p.pgf_nonneg hpos
    have hpgf1 : p.pgf ((p.totalProgenyPolynomial n).eval s) ≤ 1 := by
      simpa using p.pgf_mono hpos htop
    have herrEq : (1 - s) + ρ * ((1 - s) / (1 - ρ)) = (1 - s) / (1 - ρ) := by
      field_simp [hden.ne']; ring
    rw [totalProgeny_eval_succ, pow_succ]
    have hi := mul_le_mul_of_nonneg_left ih hρ0
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hpgf1)]

/-- The retained mass loss separates into depth, path, and total-size losses.

Paper: Quantitative-sharpening note §5.1–5.2: scalar branching, size tail, decorations. -/
theorem retainedSize_mass_defect (cost : ℝ[X]) (S : ℕ) {ρ : ℝ}
    (hmean : p.mean ≤ ρ) (hρ : ρ < 1) (hc0 : 0 ≤ cost.eval 1) (hc1 : cost.eval 1 ≤ 1) :
    1 - (p.retainedSizePolynomial cost S).eval 1 ≤
      ρ ^ (S + 1) + (1 - cost.eval 1) / (1 - ρ) +
        ∑ k ∈ (p.decoratedProgenyPolynomial cost (S + 1)).support.filter (fun k => S + 1 ≤ k),
          (p.decoratedProgenyPolynomial cost (S + 1)).coeff k := by
  have hmass := p.totalProgeny_mass_defect hmean hρ hc0 hc1 (S + 1)
  have htail := sizeTruncate_mass_complement S (p.decoratedProgenyPolynomial cost (S + 1))
  simp only [retainedSizePolynomial]
  simp only [decoratedProgenyPolynomial, eval_comp] at htail
  change 1 - (sizeTruncate S ((p.totalProgenyPolynomial (S + 1)).comp cost)).eval 1 ≤ _
  simp only [decoratedProgenyPolynomial]
  linarith

theorem retainedSize_mass_le_one (cost : ℝ[X]) (hpos : NonnegativeCoefficients cost)
    (hc1 : cost.eval 1 ≤ 1) (S : ℕ) : (p.retainedSizePolynomial cost S).eval 1 ≤ 1 := by
  have hc0 := hpos.eval_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have hmass := p.totalProgeny_eval_le hc0 zero_le_one (by simpa using hc1) (S + 1)
  have htail := sizeTruncate_mass_complement S (p.decoratedProgenyPolynomial cost (S + 1))
  have hnonneg := (p.totalProgeny_nonnegative (S + 1)).comp hpos
  have ht : 0 ≤ ∑ k ∈ (p.decoratedProgenyPolynomial cost (S + 1)).support.filter
      (fun k => S + 1 ≤ k), (p.decoratedProgenyPolynomial cost (S + 1)).coeff k :=
    Finset.sum_nonneg fun k _ => hnonneg k
  simp only [decoratedProgenyPolynomial, eval_comp] at htail ht
  change (sizeTruncate S ((p.totalProgenyPolynomial (S + 1)).comp cost)).eval 1 ≤ 1
  linarith

end EllipsoidFitting.Quantitative.OffspringLaw

end
