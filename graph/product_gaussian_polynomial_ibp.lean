import graph.truncation_variance
import quantitative.graph_degree_growth
import random_matrix.gaussian
import random_matrix.hermite_contractions
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Product gaussian polynomial ibp

This module collects the following parts, each in its own section:

- `boundary_norm`: Trace-to-norm transfer and the hereditary first-exit boundary
- `pair_linearization`: Exact local vertical Hermite linearization
- `product_gaussian_polynomial_ibp`: Polynomial integration by parts for the literal standard product Gaussian.
-/

/-! ## `boundary_norm` -/

section

/-!
# Trace-to-norm transfer and the hereditary first-exit boundary

Symmetry and integrability are proved for the actual evaluated signed
derivation vector, so the trace method applies to it directly
(`evaluate_trace_to_norm`); no second-moment-to-operator-norm inference is
used. A leading-variance bound then controls the resulting radius
(`evaluate_spectral_failure_of_variance_le`). The original graph-matrix
high-moment estimate remains an explicit hypothesis about the evaluated
matrix: this file proves its consequence, not that estimate. An omitted squared
mass of order `K⁻ᴹ`, with `M > 6`, gives a boundary radius negligible compared
with the sharpened slack at the constructed activation degree.
-/

open Matrix Filter Topology Asymptotics MeasureTheory
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative

theorem evaluate_isPolyFn {d m : ℕ} (f : DerivationTree →₀ ℝ) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => evaluate v f i j) := by
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply IsPolyFn.sum
  intro t ht
  exact ((Cactus.encode t).toShape.matrix_isPolyFn i j).smul (f t)

theorem evaluate_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : (evaluate v f).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(Cactus.encode_matrix_isSymm t v).apply]

theorem evaluate_trace_pow_integrable {d m : ℕ} (f : DerivationTree →₀ ℝ) (k : ℕ) :
    Integrable (fun v : Fin m → Fin d → ℝ => (evaluate v f ^ k).trace)
      (gaussianSample d m) :=
  (IsPolyFn.trace_pow (evaluate_isPolyFn f) k).integrable

/-- Apply the proved trace transfer directly to a retained or first-exit
matrix, given the original high-moment estimate at the chosen order.

Paper: Quantitative-sharpening note §7.3: trace order and norm transfer. -/
theorem evaluate_trace_to_norm {d m q : ℕ} (f : DerivationTree →₀ ℝ)
    {B δ a : ℝ} (hd : 0 < d) (hq : 0 < q) (hB : 0 < B)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ)
    (hmom : ∫ v, (evaluate v f ^ (2 * q)).trace ∂gaussianSample d m ≤
      d * B ^ (2 * q)) :
    gaussianSample d m {v | ¬ QFBound (evaluate v f) ((1 + δ) * B)} ≤
      ENNReal.ofReal ((d : ℝ) ^ (-a)) :=
  Quantitative.trace_to_norm_relative_margin (gaussianSample d m)
    (fun v => evaluate v f) (evaluate_isSymm f) hd hq hB hδ hδ1 horder
    (evaluate_trace_pow_integrable f (2 * q)) hmom

/-- Radius obtained from the graph-matrix moment base and the relative
trace-to-norm margin. -/
noncomputable def boundaryRadius (δ E e : ℝ) : ℝ :=
  (1 + δ) * (2 * Real.sqrt E + e)

/-- Variance domination enlarges the original moment radius monotonically.
The high-moment hypothesis is the original graph-matrix estimate for `f`. -/
theorem evaluate_spectral_failure_of_variance_le {d m q : ℕ}
    (f : DerivationTree →₀ ℝ) (γ : ℝ) {E e δ a : ℝ}
    (hvar : leadingVariance γ f ≤ E) (_hE : 0 ≤ E) (he : 0 < e)
    (hd : 0 < d) (hq : 0 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (horder : (a + 1) * Real.log d ≤ (q : ℝ) * δ)
    (hmom : ∫ v, (evaluate v f ^ (2 * q)).trace ∂gaussianSample d m ≤
      d * (2 * Real.sqrt (leadingVariance γ f) + e) ^ (2 * q)) :
    gaussianSample d m {v | ¬ QFBound (evaluate v f) (boundaryRadius δ E e)} ≤
      ENNReal.ofReal ((d : ℝ) ^ (-a)) := by
  apply evaluate_trace_to_norm f hd hq (by positivity) hδ hδ1 horder
  apply hmom.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply pow_le_pow_left₀ (by positivity)
  have hs := Real.sqrt_le_sqrt hvar
  linarith

theorem boundaryRadius_nonneg {δ E e : ℝ} (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    0 ≤ boundaryRadius δ E e := by
  unfold boundaryRadius
  positivity

/-- Passing from squared mass to a norm loses exactly half the power. -/
theorem sqrt_neg_rpow (K M : ℝ) (hK : 0 ≤ K) :
    Real.sqrt (K ^ (-M)) = K ^ (-(M / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hK]
  congr 1
  ring

/-- A relative moment margin at most one costs only a fixed factor in the
boundary radius, independently of dimension, arity, and the cutoff. -/
theorem boundaryRadius_le_power {δ E e K M : ℝ} (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ e) (hK : 0 ≤ K) (hE : E ≤ K ^ (-M)) :
    boundaryRadius δ E e ≤ 4 * K ^ (-(M / 2)) + 2 * e := by
  have hs : Real.sqrt E ≤ K ^ (-(M / 2)) := by
    rw [← sqrt_neg_rpow K M hK]
    exact Real.sqrt_le_sqrt hE
  have hbase : 0 ≤ 2 * Real.sqrt E + e := by positivity
  have hmul := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith) hbase
  unfold boundaryRadius
  linarith

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `pair_linearization` -/

section

/-!
# Exact local vertical Hermite linearization

These are identities for the actual sample coordinates and source labeling
weights. A fresh pair contraction has leading coefficient m/d² and a terminal
h₂ contraction has leading coefficient 2m/d². Both leave explicit higher
Hermite remainders and an exact correction for already used sample labels.
The identities hold even in dimension zero, using total real division.

The algebra is adapted from commit 0444a4d, Graph/PairLinearization.lean.
It does not bound the norm of any remainder, global collision, inverse tail,
or joint seed diagonal/Woodbury correction.
-/

open scoped BigOperators Classical
open Polynomial

namespace EllipsoidFitting.Graph.PairLinearization

noncomputable def pairRemainder (d : ℕ) (x y : ℝ) : ℝ :=
  (sampleHermite d 2).eval x * (sampleHermite d 2).eval y +
    ((sampleHermite d 2).eval x + (sampleHermite d 2).eval y) / d

/-- The exact product of two coinciding h₁ edge pairs. -/
theorem pair_square (d : ℕ) (x y : ℝ) :
    x ^ 2 * y ^ 2 = 1 / (d : ℝ) ^ 2 + pairRemainder d x y := by
  simp only [pairRemainder, sampleHermite_two, eval_sub, eval_pow, eval_X, eval_C]
  simp only [div_eq_mul_inv ]
  ring

noncomputable def terminalRemainder (d : ℕ) (x : ℝ) : ℝ :=
  (sampleHermite d 4).eval x + (4 / (d : ℝ)) * (sampleHermite d 2).eval x

/-- The terminal h₂ contraction has an intrinsic factor two. -/
theorem terminal_square (d : ℕ) (x : ℝ) :
    ((sampleHermite d 2).eval x) ^ 2 = 2 / (d : ℝ) ^ 2 + terminalRemainder d x := by
  simp [terminalRemainder, sampleHermite , div_eq_mul_inv ]
  ring

/-- Separate unrestricted label choices from the exact excluded-label count. -/
theorem sum_fresh {α : Type*} [Fintype α] (used : Finset α) (c : ℝ) (r : α → ℝ) :
    (∑ a ∈ usedᶜ, (c + r a)) =
      (Fintype.card α : ℝ) * c + (∑ a ∈ usedᶜ, r a) - (used.card : ℝ) * c := by
  have hcard : ((usedᶜ).card : ℝ) + (used.card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast used.card_compl_add_card
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination c * hcard

/-- Two fresh vertices use distinct labels, including when none are available. -/
theorem sum_two_fresh_const {α : Type*} [Fintype α]
    (used : Finset α) (c : ℝ) :
    (∑ a ∈ usedᶜ, ∑ _b ∈ (insert a used)ᶜ, c) =
      ((Fintype.card α : ℝ) - used.card) *
        ((Fintype.card α : ℝ) - used.card - 1) * c := by
  have hcard : ((usedᶜ).card : ℝ) + (used.card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast used.card_compl_add_card
  have hinner : ∀ a ∈ usedᶜ, (∑ _b ∈ (insert a used)ᶜ, c) =
      ((Fintype.card α : ℝ) - used.card - 1) * c := by
    intro a ha
    have hnot : a ∉ used := Finset.mem_compl.mp ha
    have hinsert : (((insert a used)ᶜ).card : ℝ) + ((used.card : ℝ) + 1) =
        (Fintype.card α : ℝ) := by
      have hh := (insert a used).card_compl_add_card
      rw [Finset.card_insert_of_notMem hnot] at hh
      exact_mod_cast hh
    simp only [Finset.sum_const, nsmul_eq_mul]
    linear_combination c * hinsert
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination (((Fintype.card α : ℝ) - used.card - 1) * c) * hcard

theorem sum_fresh_pair {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (used : Finset (Fin m)) (i j : Fin d) :
    (∑ a ∈ usedᶜ, (v a i) ^ 2 * (v a j) ^ 2) =
      (m : ℝ) / (d : ℝ) ^ 2 +
        (∑ a ∈ usedᶜ, pairRemainder d (v a i) (v a j)) -
        (used.card : ℝ) / (d : ℝ) ^ 2 := by
  have hcard : ((usedᶜ).card : ℝ) + (used.card : ℝ) = m := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using used.card_compl_add_card :
      usedᶜ.card + used.card = m)
  simp_rw [pair_square d]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination (1 / (d : ℝ) ^ 2) * hcard

theorem sum_fresh_terminal {d m : ℕ} (v : Fin m → Fin d → ℝ)
    (used : Finset (Fin m)) (i : Fin d) :
    (∑ a ∈ usedᶜ, ((sampleHermite d 2).eval (v a i)) ^ 2) =
      (2 * m : ℝ) / (d : ℝ) ^ 2 +
        (∑ a ∈ usedᶜ, terminalRemainder d (v a i)) -
        (2 * used.card : ℝ) / (d : ℝ) ^ 2 := by
  have hcard : ((usedᶜ).card : ℝ) + (used.card : ℝ) = m := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using used.card_compl_add_card :
      usedᶜ.card + used.card = m)
  simp_rw [terminal_square]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linear_combination (2 / (d : ℝ) ^ 2) * hcard

/-- The local pair identity with an arbitrary actual source-labeling weight. -/
theorem pair_labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m)
    (c : Fin τ.circles ↪ Fin d) (i j : Fin d) :
    (∑ a ∈ (Finset.univ.map s)ᶜ,
      (v a i) ^ 2 * (v a j) ^ 2 * τ.labelingWeight v s c) =
      ((m : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c +
        (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
          τ.labelingWeight v s c -
        ((τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c := by
  rw [← Finset.sum_mul, sum_fresh_pair]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  ring

theorem terminal_labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (s : Fin τ.squares ↪ Fin m)
    (c : Fin τ.circles ↪ Fin d) (i : Fin d) :
    (∑ a ∈ (Finset.univ.map s)ᶜ,
      ((sampleHermite d 2).eval (v a i)) ^ 2 * τ.labelingWeight v s c) =
      ((2 * m : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c +
        (∑ a ∈ (Finset.univ.map s)ᶜ, terminalRemainder d (v a i)) *
          τ.labelingWeight v s c -
        ((2 * τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c := by
  rw [← Finset.sum_mul, sum_fresh_terminal]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  ring

/-- Both pair matchings together have calibrated leading factor γ. -/
theorem two_pair_labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) (i j : Fin d) :
    (∑ _k : Fin 2, ∑ a ∈ (Finset.univ.map s)ᶜ,
      (v a i) ^ 2 * (v a j) ^ 2 * τ.labelingWeight v s c) =
      γ * τ.labelingWeight v s c +
        2 * (∑ a ∈ (Finset.univ.map s)ᶜ, pairRemainder d (v a i) (v a j)) *
          τ.labelingWeight v s c -
        ((2 * τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    pair_labelingWeight τ v s c i j, hratio]
  ring

/-- A single terminal matching has the same calibrated leading factor γ. -/
theorem seed_terminal_labelingWeight (τ : BipartiteShape) {d m : ℕ}
    (v : Fin m → Fin d → ℝ) (γ : ℝ)
    (hratio : (m : ℝ) / (d : ℝ) ^ 2 = γ / 2)
    (s : Fin τ.squares ↪ Fin m) (c : Fin τ.circles ↪ Fin d) (i : Fin d) :
    (∑ a ∈ (Finset.univ.map s)ᶜ,
      ((sampleHermite d 2).eval (v a i)) ^ 2 * τ.labelingWeight v s c) =
      γ * τ.labelingWeight v s c +
        (∑ a ∈ (Finset.univ.map s)ᶜ, terminalRemainder d (v a i)) *
          τ.labelingWeight v s c -
        ((2 * τ.squares : ℝ) / (d : ℝ) ^ 2) * τ.labelingWeight v s c := by
  rw [terminal_labelingWeight τ v s c i]
  have hm : (2 * m : ℝ) / (d : ℝ) ^ 2 = γ := by
    calc
      _ = 2 * ((m : ℝ) / (d : ℝ) ^ 2) := by ring
      _ = _ := by rw [hratio]; ring
  rw [hm]

end EllipsoidFitting.Graph.PairLinearization

end

/-! ## `product_gaussian_polynomial_ibp` -/

section

/-! Polynomial integration by parts for the literal standard product Gaussian. -/
open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical ENNReal NNReal

namespace EllipsoidFitting.Graph.GaussianQuadratic

noncomputable def standardGaussian (d : ℕ) : Measure (Fin d  →  ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

instance standardGaussian_probability (d : ℕ) : IsProbabilityMeasure (standardGaussian d) := by
  unfold standardGaussian
  infer_instance

theorem integrable_polynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Integrable (fun z => MvPolynomial.eval z P) (standardGaussian d) := by
  have heq : (fun z : Fin d  →  ℝ => MvPolynomial.eval z P) =
      fun z => ∑ s ∈ P.support, P.coeff s * ∏ i, z i ^ s i := by
    funext z
    exact MvPolynomial.eval_eq' z P
  rw [heq]
  refine integrable_finsetSum _ fun s _ => ?_
  exact (Integrable.fintype_prod
    (f := fun i (x : ℝ) => x ^ s i) (μ := fun _ : Fin d => gaussianReal 0 1)
    (fun i => gaussian_pow_integrable 1 (s i))).const_mul _

theorem memLp_polynomial_eval_nat {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    MemLp (fun z => MvPolynomial.eval z P) (n : ℝ≥0∞) (standardGaussian d) := by
  have hm : AEStronglyMeasurable (fun z : Fin d  →  ℝ => MvPolynomial.eval z P)
      (standardGaussian d) := P.continuous_eval.measurable.aestronglyMeasurable
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using memLp_zero_iff_aestronglyMeasurable.mpr hm
  have hi : Integrable (fun z : Fin d  →  ℝ => ‖MvPolynomial.eval z P‖ ^ n)
      (standardGaussian d) := by
    simpa only [map_pow, norm_pow] using (integrable_polynomial_eval (P ^ n)).norm
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast hn) (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

private noncomputable def scalarMoment (n : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ n ∂gaussianReal 0 1

private theorem scalarMoment_step (n : ℕ) :
    scalarMoment (n + 1) = (n : ℝ) * scalarMoment (n - 1) := by
  cases n with
  | zero => simp [scalarMoment, integral_id_gaussianReal]
  | succ n =>
    simpa only [scalarMoment, Nat.succ_eq_add_one, Nat.add_sub_cancel,
      NNReal.coe_one, one_mul] using integral_gaussian_pow_add_two (1 : ℝ≥0) n

private theorem eval_monomial_full {d : ℕ} (s : Fin d  →₀ ℕ) (a : ℝ) (z : Fin d  →  ℝ) :
    MvPolynomial.eval z (MvPolynomial.monomial s a) = a * ∏ i, z i ^ s i := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype s (fun i n => z i ^ n) (fun i => pow_zero (z i))

private theorem integral_eval_monomial {d : ℕ} (s : Fin d  →₀ ℕ) (a : ℝ) :
    (∫ z, MvPolynomial.eval z (MvPolynomial.monomial s a) ∂standardGaussian d) =
      a * ∏ i, scalarMoment (s i) := by
  simp only [eval_monomial_full, integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ s i)

/-- The derivative is the actual partial derivative of the original polynomial. -/
theorem integral_coordinate_mul_eval {d : ℕ} (i : Fin d)
    (P : MvPolynomial (Fin d) ℝ) :
    (∫ z, z i * MvPolynomial.eval z P ∂standardGaussian d) =
      ∫ z, MvPolynomial.eval z (MvPolynomial.pderiv i P) ∂standardGaussian d := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    have hm : (fun z : Fin d  →  ℝ => z i * MvPolynomial.eval z (MvPolynomial.monomial s a)) =
        fun z => MvPolynomial.eval z (MvPolynomial.monomial (s + Finsupp.single i 1) a) := by
      funext z
      simp only [eval_monomial_full, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
      have hs : (∏ j : Fin d, z j ^ (Finsupp.single i 1) j) = z i := by
        simp [Finsupp.single_apply]
      rw [hs]
      ring
    rw [hm, integral_eval_monomial, MvPolynomial.pderiv_monomial,
      integral_eval_monomial]
    let sp : Fin d →₀ ℕ := s + Finsupp.single i 1
    let sm : Fin d →₀ ℕ := s - Finsupp.single i 1
    change a * (∏ j : Fin d, scalarMoment (sp j)) =
      a * (s i : ℝ) * (∏ j : Fin d, scalarMoment (sm j))
    have ho : (∏ j ∈ Finset.univ.erase i, scalarMoment (sp j)) =
        ∏ j ∈ Finset.univ.erase i, scalarMoment (sm j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [sp, sm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        ite_eq_right hji.symm, Nat.add_zero, Nat.sub_zero]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d => scalarMoment (sp j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d => scalarMoment (sm j))
        (Finset.mem_univ i), ho]
    simp only [sp, sm, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [scalarMoment_step]
    ring
  | add P Q hP hQ =>
    have hleft (R : MvPolynomial (Fin d) ℝ) :
        Integrable (fun z => z i * MvPolynomial.eval z R) (standardGaussian d) := by
      have heq : (fun z : Fin d → ℝ =>
          MvPolynomial.eval z ((MvPolynomial.X i : MvPolynomial (Fin d) ℝ) * R)) =
          (fun z => z i * MvPolynomial.eval z R) := by
        funext z
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [← heq]
      exact integrable_polynomial_eval ((MvPolynomial.X i : MvPolynomial (Fin d) ℝ) * R)
    simp only [map_add, mul_add]
    rw [integral_add (hleft P) (hleft Q),
      integral_add (integrable_polynomial_eval (MvPolynomial.pderiv i P))
        (integrable_polynomial_eval (MvPolynomial.pderiv i Q)), hP, hQ]

end EllipsoidFitting.Graph.GaussianQuadratic

end
