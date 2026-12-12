import quantitative.variance_chebyshev
import graph.first.exit
import linalg.psd
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import quantitative.calibration

/-!
# Coefficient bounds

This module collects the following parts, each in its own section:

- `chebyshev_polynomial_envelope`: A polynomial-moment envelope for the Chebyshev prefix
- `coefficient_bounds`: Coefficient bounds for the concrete size-truncated proper expansion
-/

/-! ## `chebyshev_polynomial_envelope` -/

section

/-!
# A polynomial-moment envelope for the Chebyshev prefix

The exponent is quadratic in the degree, while the prefactor is only n+1.
Thus a sharp spectral moment at a quadratically enlarged order bounds the
prefix without paying an exponential coefficient-mass loss in its degree.
The proof uses only the actual Chebyshev recurrences and Bernoulli's inequality.
-/

open Polynomial

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

private noncomputable def chebT (n : ℕ) (x : ℝ) : ℝ := (Chebyshev.T ℝ n).eval x
private noncomputable def chebPreviousU (n : ℕ) (x : ℝ) : ℝ :=
  (Chebyshev.U ℝ ((n : ℤ)-1)).eval x

private theorem chebT_step (n : ℕ) (x : ℝ) :
    chebT (n+1) x=x*chebT n x+(x^2-1)*chebPreviousU n x := by
  have h := congrArg (fun P : ℝ[X] => P.eval x)
    (Chebyshev.T_eq_X_mul_T_sub_pol_U (R := ℝ) ((n : ℤ)-1))
  rw [show (n : ℤ)-1+2=((n+1 : ℕ) : ℤ) by omega,
    show (n : ℤ)-1+1=(n : ℤ) by omega] at h
  simp only [eval_sub,eval_mul,eval_X,eval_one,eval_pow] at h
  unfold chebT chebPreviousU
  nlinarith [h]

private theorem chebPreviousU_step (n : ℕ) (x : ℝ) :
    chebPreviousU (n+1) x=chebT n x+x*chebPreviousU n x := by
  have h := congrArg (fun P : ℝ[X] => P.eval x)
    (Chebyshev.T_eq_U_sub_X_mul_U (R := ℝ) (n : ℤ))
  simp only [eval_sub,eval_mul,eval_X] at h
  unfold chebT chebPreviousU
  rw [show ((n+1 : ℕ) : ℤ)-1=(n : ℤ) by omega]
  linarith [h]

/-- The positive exterior recurrences preserve the useful comparison
U_{n-1}(x) ≤ n T_n(x), and give T_n(x) ≤ x^(n²). -/
private theorem cheb_exterior_state (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ chebT n x ∧ 0 ≤ chebPreviousU n x ∧
      chebPreviousU n x ≤ n*chebT n x ∧ chebT n x ≤ x^(n*n) := by
  induction n with
  | zero => simp [chebT,chebPreviousU]
  | succ n ih =>
    have hx0 : 0 ≤ x := by linarith
    have hx2 : 0 ≤ x^2-1 := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht0 : 0 ≤ chebT n x := by linarith [ih.1]
    have htx : x*chebT n x ≤ chebT (n+1) x := by
      rw [chebT_step]
      nlinarith [mul_nonneg hx2 ih.2.1]
    have ht1 : 1 ≤ chebT (n+1) x := by
      have hh := mul_le_mul hx ih.1 (by norm_num : (0 : ℝ) ≤ 1) hx0
      nlinarith [hh]
    have hv0 : 0 ≤ chebPreviousU (n+1) x := by
      rw [chebPreviousU_step]
      exact add_nonneg ht0 (mul_nonneg hx0 ih.2.1)
    have hv : chebPreviousU (n+1) x ≤ (n+1 : ℕ)*chebT (n+1) x := by
      calc
        _ = chebT n x+x*chebPreviousU n x := chebPreviousU_step n x
        _ ≤ chebT n x+x*((n : ℝ)*chebT n x) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih.2.2.1 hx0)
        _ ≤ ((n : ℝ)+1)*(x*chebT n x) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ x-1) ht0]
        _ ≤ ((n : ℝ)+1)*chebT (n+1) x :=
          mul_le_mul_of_nonneg_left htx (by positivity)
        _ = (n+1 : ℕ)*chebT (n+1) x := by push_cast; ring
    have hb : 1+(n : ℝ)*(x^2-1) ≤ (x^2)^n := by
      have hh := one_add_mul_le_pow (a := x^2-1) (by nlinarith : -2 ≤ x^2-1) n
      simpa only [add_sub_cancel] using hh
    have hc : x+(n : ℝ)*(x^2-1) ≤ x^(2*n+1) := by
      calc
        _ ≤ x*(1+(n : ℝ)*(x^2-1)) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ x-1) (mul_nonneg hn0 hx2)]
        _ ≤ x*(x^2)^n := mul_le_mul_of_nonneg_left hb hx0
        _ = x^(2*n+1) := by rw [pow_add,pow_mul]; ring
    have hp : chebT (n+1) x ≤ x^((n+1)*(n+1)) := by
      calc
        _ = x*chebT n x+(x^2-1)*chebPreviousU n x := chebT_step n x
        _ ≤ (x+(n : ℝ)*(x^2-1))*chebT n x := by
          nlinarith [mul_le_mul_of_nonneg_left ih.2.2.1 hx2]
        _ ≤ x^(2*n+1)*chebT n x := mul_le_mul_of_nonneg_right hc ht0
        _ ≤ x^(2*n+1)*x^(n*n) := mul_le_mul_of_nonneg_left ih.2.2.2 (pow_nonneg hx0 _)
        _ = x^((n+1)*(n+1)) := by rw [← pow_add]; congr 1; ring
    exact ⟨ht1,hv0,hv,hp⟩

/-- A real polynomial envelope outside the semicircle support. -/
theorem chebyshevU_exterior_polynomial_bound (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |(Chebyshev.U ℝ n).eval x| ≤ (n+1 : ℕ)*x^((n+1)^2) := by
  have hs := cheb_exterior_state (n+1) hx
  have hu : chebPreviousU (n+1) x=(Chebyshev.U ℝ n).eval x := by
    unfold chebPreviousU
    rw [show ((n+1 : ℕ) : ℤ)-1=(n : ℤ) by omega]
  rw [← hu,abs_of_nonneg hs.2.1]
  calc
    _ ≤ (n+1 : ℕ)*chebT (n+1) x := hs.2.2.1
    _ ≤ (n+1 : ℕ)*x^((n+1)*(n+1)) :=
      mul_le_mul_of_nonneg_left hs.2.2.2 (by positivity)
    _ = _ := by rw [pow_two]

private theorem abs_chebyshevU_eval_abs (n : ℕ) (x : ℝ) :
    |(Chebyshev.U ℝ n).eval (|x|)| = |(Chebyshev.U ℝ n).eval x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx),Chebyshev.U_eval_neg,abs_mul]
    have hh : |((n : ℤ).negOnePow : ℝ)|=1 := by
      exact_mod_cast Int.abs_negOnePow (n : ℤ)
    rw [hh,one_mul]

/-- The whole real line is controlled by a quadratic enlargement of the
moment order. In particular the bound is n+1 on the whole interval [-1,1]. -/
theorem chebyshevU_polynomial_envelope (n : ℕ) (x : ℝ) :
    |(Chebyshev.U ℝ n).eval x| ≤
      (n+1 : ℕ)*(max 1 |x|)^((n+1)^2) := by
  by_cases hx : |x| ≤ 1
  · have hb : |(Chebyshev.U ℝ n).eval x| ≤ (n+1 : ℕ) := by
      simpa [chebRatio] using
        abs_chebyshevU_eval_le_chebRatio n (le_refl (1 : ℝ)) hx
    simpa only [max_eq_left hx,one_pow,mul_one] using hb
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hx)),← abs_chebyshevU_eval_abs n x]
    exact chebyshevU_exterior_polynomial_bound n (le_of_lt (lt_of_not_ge hx))

/-- The actual variance-one prefix has only a linear prefactor. Its required
spectral moment order is quadratic in the degree. -/
theorem varianceChebyshev_one_polynomial_envelope (n : ℕ) (x : ℝ) :
    |(Quantitative.varianceChebyshev 1 n).eval x| ≤
      (n+1 : ℕ)*(max 1 (|x|/2))^((n+1)^2) := by
  rw [Quantitative.varianceChebyshev_eval 1 (by norm_num)]
  simp only [Real.sqrt_one,one_pow,one_mul,mul_one]
  simpa only [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] using chebyshevU_polynomial_envelope n (x/2)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `coefficient_bounds` -/

section

/-!
# Coefficient bounds for the concrete size-truncated proper expansion

Uniformly bounded activation coefficients give an exponential bound in total
decorated size for each signed derivation coefficient. The degree-independent
tree count then bounds the absolute coefficient sum `finiteCoefficientL1` of
any signed tree vector at a size cap `U` by `(2 U + 1) * 80^U`, and
`3 (2 S + 1) 80^S ≤ exp(85 (S + 1))`.

`coefficientMomentFactor` is the deterministic coefficient factor of
Proposition 5.31; its `exp(O(K⁴))` bound is proved in `UniformNonideal`. The
actual nonlinear coefficients `activationCoefficients` of the positive localized
activation are defined in `quantitative/localized_positive.lean` and bounded by
five in `quantitative/positive_parameters.lean`.
-/

namespace EllipsoidFitting.Graph

open Quantitative
open scoped Classical BigOperators

/-- Absolute coefficient sum of a finitely supported coefficient vector,
before any graph-isomorphism collection. -/
noncomputable def finiteCoefficientL1 {α : Type*} (f : α →₀ ℝ) : ℝ :=
  f.sum (fun _ a => |a|)

theorem finiteCoefficientL1_nonneg {α : Type*} (f : α →₀ ℝ) :
    0 ≤ finiteCoefficientL1 f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

@[simp] theorem finiteCoefficientL1_zero {α : Type*} :
    finiteCoefficientL1 (0 : α →₀ ℝ) = 0 := by simp [finiteCoefficientL1]

@[simp] theorem finiteCoefficientL1_single {α : Type*} (a : α) (c : ℝ) :
    finiteCoefficientL1 (Finsupp.single a c) = |c| := by
  classical
  simp [finiteCoefficientL1]

theorem finiteCoefficientL1_add_le {α : Type*} (f g : α →₀ ℝ) :
    finiteCoefficientL1 (f + g) ≤ finiteCoefficientL1 f + finiteCoefficientL1 g := by
  classical
  unfold finiteCoefficientL1
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ (by simp),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _ => abs_add_le (f a) (g a))

theorem finiteCoefficientL1_sum_le {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℝ) :
    finiteCoefficientL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, finiteCoefficientL1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (finiteCoefficientL1_add_le _ _).trans (add_le_add_right ih _)

theorem finiteCoefficientL1_smul {α : Type*} (c : ℝ) (f : α →₀ ℝ) :
    finiteCoefficientL1 (c • f) = |c| * finiteCoefficientL1 f := by
  classical
  unfold finiteCoefficientL1
  rw [Finsupp.sum_of_support_subset (c • f) Finsupp.support_smul _ (by simp)]
  simp [Finsupp.sum, abs_mul, Finset.mul_sum]

/-- The deterministic coefficient factor appearing in Proposition 5.31.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
noncomputable def coefficientMomentFactor (l1 q : ℝ) (Dv : ℕ) : ℝ :=
  (3 * l1) ^ (3 * Dv) * (q * Dv) ^ 2

theorem coefficientMomentFactor_nonneg {l1 q : ℝ} (h : 0 ≤ l1) (Dv : ℕ) :
    0 ≤ coefficientMomentFactor l1 q Dv := by
  unfold coefficientMomentFactor
  positivity

/-- The elementary coefficient bound is uniformly exponential in decorated size. -/
theorem three_coefficient_bound_le_exp (S : ℕ) :
    3 * (((2 * S + 1 : ℕ) : ℝ) * 80 ^ S) ≤ Real.exp (85 * (S + 1 : ℝ)) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have hlinear : ((2 * S + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (S : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      Real.add_one_le_exp (2 * (S : ℝ))
  have h80 : (80 : ℝ) ≤ Real.exp 80 := by linarith [Real.add_one_le_exp 80]
  have hpow : (80 : ℝ) ^ S ≤ Real.exp ((S : ℝ) * 80) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h80 S
  calc
    _ ≤ Real.exp 3 * (Real.exp (2 * (S : ℝ)) * Real.exp ((S : ℝ) * 80)) :=
      mul_le_mul h3 (mul_le_mul hlinear hpow (by positivity) (Real.exp_nonneg _))
        (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (3 + (2 * (S : ℝ) + (S : ℝ) * 80)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)])

namespace ProperRecursion

/-- The zero linear coefficient excludes unary terminal attachments from
every nonzero derivation of the signed recursion. -/
theorem fullCoefficient_nonzero_proper (b : ℕ → ℝ) (L D : ℕ) (hb : b 1 = 0)
    (t : DerivationTree) (ht : fullCoefficient b L D t ≠ 0) : Cactus.Proper t := by
  match t with
  | .node l ts =>
    have hroot : l ≤ L ∧ ts.length ≤ D := by
      by_contra hn
      exact ht (by simp [fullCoefficient, hn])
    have hp : (ts.map (fullCoefficient b L D)).prod ≠ 0 := by
      intro hz
      exact ht (by simp [fullCoefficient, hroot, hz])
    apply Cactus.Proper.node_iff.mpr
    constructor
    · intro hlen
      exact ht (by simp [fullCoefficient, hroot, hlen, hb])
    · intro u hu
      apply fullCoefficient_nonzero_proper b L D hb u
      intro hz
      exact hp (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u, hu, hz⟩))
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

/-- Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem fullCoefficient_abs_le (b : ℕ → ℝ) (L D : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ j, |b j| ≤ B) (t : DerivationTree) : |fullCoefficient b L D t| ≤ B ^ t.cost := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  match t with
  | .node l ts =>
    have hchild : ∀ u ∈ ts, |fullCoefficient b L D u| ≤ B ^ u.cost := by
      intro u hu
      exact fullCoefficient_abs_le b L D hB hb u
    have hp : |(ts.map (fullCoefficient b L D)).prod| ≤ B ^ (ts.map DerivationTree.cost).sum := by
      induction ts with
      | nil => simp
      | cons u us ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
        exact mul_le_mul (hchild u (by simp))
          (ih (fun v hv => hchild v (by simp [hv]))) (abs_nonneg _) (pow_nonneg hB0 _)
    rw [fullCoefficient]
    split_ifs with hroot
    · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        DerivationTree.cost_node]
      calc
        |b ts.length| * |(ts.map (fullCoefficient b L D)).prod| ≤
            B * B ^ (ts.map DerivationTree.cost).sum :=
          mul_le_mul (hb _) hp (abs_nonneg _) hB0
        _ = B ^ (1 + (ts.map DerivationTree.cost).sum) := by rw [pow_add, pow_one]
        _ ≤ _ := pow_le_pow_right₀ hB (by omega)
    · simp only [abs_zero]
      exact pow_nonneg hB0 _
termination_by t.cost
decreasing_by exact DerivationTree.cost_lt_parent _ hu

theorem retained_coefficient_abs_le (b : ℕ → ℝ) (L D S : ℕ)
    (hb : ∀ j, |b j| ≤ 5) (t : DerivationTree) (ht : t ∈ (retained b L D S).support) :
    |retained b L D S t| ≤ 5 ^ t.cost := by
  have hcost := retained_support_cost b L D S t ht
  change |retainedCoefficient b L D S t| ≤ _
  rw [retainedCoefficient, ite_eq_left hcost]
  exact fullCoefficient_abs_le b L D (by norm_num) hb t

/-- Uniform counting at a size cap applies to any actual signed tree vector,
before any isomorphism classes are collected.

Paper: Quantitative-sharpening note §6 and §8: geometry and coefficient budgets. -/
theorem tree_coefficient_envelope (f : DerivationTree →₀ ℝ) (U : ℕ)
    (hcost : ∀ t ∈ f.support, t.cost ≤ U)
    (hcoeff : ∀ t ∈ f.support, |f t| ≤ 5 ^ t.cost) :
    finiteCoefficientL1 f ≤ ((2 * U + 1 : ℕ) : ℝ) * 80 ^ U := by
  have h := DerivationCode.sum_abs_le f.support U f (by norm_num : (1 : ℝ) ≤ 5) hcost hcoeff
  change finiteCoefficientL1 f ≤ _ at h
  convert h using 1
  rw [pow_mul, mul_assoc, ← mul_pow]
  norm_num

end ProperRecursion
end EllipsoidFitting.Graph

end
