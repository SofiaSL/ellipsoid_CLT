import graph.semicircle.window
import graph.fixed.word
import graph.norm.weighted_tail
import graph.scalar.count_budget
import quantitative.graph_degree_growth
import graph.k2.graph_noise_allocation

/-!
# Fixed word

This module collects the following parts, each in its own section:

- `fixed_word_tail_moment`: The actual norm-tail moment after a fixed-word count
- `fixed_word_eventual`: Uniform actual norm-tail moments at the prescribed trace order
-/

/-! ## `fixed_word_tail_moment` -/

section

/-!
# The actual norm-tail moment after a fixed-word count

The fixed proper-word theorem supplies the moment bound, so coefficient
words can be summed only after graph classes are collected.  A full inverse
dimension in the norm depletion then pays the quadratic arity exponential.
The last theorem retains both required numerical size conditions explicitly;
it makes no assumption of a finite-word moment bound.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative ProperRecursion

theorem integral_nonnegative_evaluate_trace_pow_le_fixed_words {d m k D : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d) (hk : 0 < k)
    (hf : ∀ t, 0 ≤ f t) (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase (k*D) : ℝ)/d ≤ 1/2) :
    (∫ v : Fin m → Fin d → ℝ, (evaluate v f^k).trace ∂gaussianSample d m) ≤ (d : ℝ)*(4*finiteCoefficientL1 f)^k := by
  rw [TraceWords.integral_evaluate_trace_pow_eq_words]
  have hsum : (∑ word : Fin k → f.support, ∏ i, f (word i).val)=finiteCoefficientL1 f^k := by
    calc
      _ = ∑ word : Fin k → f.support, ∏ i, |f (word i).val| := by
        apply Finset.sum_congr rfl
        intro word _
        apply Finset.prod_congr rfl
        intro i _
        exact (abs_of_nonneg (hf _)).symm
      _ = _ := NormalizedCoefficients.sum_word_abs_coefficients_eq_l1_pow f k
  calc
    _ ≤ ∑ word : Fin k → f.support, (∏ i, f (word i).val)*((d : ℝ)*4^k) := by
      apply Finset.sum_le_sum
      intro word _
      have hc : (∑ i, (word i).val.cost) ≤ k*D := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcost (word i).val (word i).property)
      exact mul_le_mul_of_nonneg_left
        (integral_fixed_proper_word_trace_le (fun i => (word i).val) hk hd
          (fun i => hproper (word i).val (word i).property) hc hcal hγ hγ1 hsmall)
        (Finset.prod_nonneg (fun i _ => hf _))
    _ = _ := by rw [← Finset.sum_mul,hsum,mul_pow]; ring

end OriginalEstimatesProof.CorePhysical

namespace HorizontalJoin

open Quantitative ProperRecursion IsomorphismReduction OriginalEstimatesProof CorePhysical

/-- A concrete fixed-proper-word count controls the actual signed norm tail.
Its only graph-size condition is a polynomial in the total original cost. -/
theorem normBacktrackCorrection_trace_moment_le_fixed_word_radius
    {d m D n q : ℕ} {γ : ℝ} (hd : 0 < d) (hm : 0 < m) (hq : 0 < q)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hsmall : (fixedWordCoreBase (((n+1)*(2*q))*D) : ℝ)/d ≤ 1/2) :
    |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f (n+2) v^(2*q)).trace
      ∂gaussianSample d m| ≤ (d : ℝ)*
        (((((n+2)*D:ℕ):ℝ)^2/d+(((n+2)*D:ℕ):ℝ)^2/m) *
          (4*finiteCoefficientL1 (collect f))^(n+1))^(2*q) := by
  let g := NonnegativeMoments.absolute (collect f)
  let B : ℝ := (((n+2)*D:ℕ):ℝ)^2/d+(((n+2)*D:ℕ):ℝ)^2/m
  have hsub : g.support⊆f.support := by
    simpa only [g,NonnegativeMoments.absolute_support] using collect_support f
  have hcost : ∀ t ∈ g.support, t.cost ≤ D := by
    intro t ht
    have hs := hsize t (hsub ht)
    rw [Cactus.encode_vertexCount] at hs
    omega
  have hbase := integral_nonnegative_evaluate_trace_pow_le_fixed_words g hd
    (Nat.mul_pos (by omega : 0 < n+1) (by omega : 0 < 2*q))
    (NonnegativeMoments.absolute_nonneg _) (fun t ht => hproper t (hsub ht)) hcost
    hcal hγ hγ1 hsmall
  have hbound := normBacktrackCorrection_trace_moment_le_base hd hm hγ hcal f hvar hsize
    (n := n) (q := q)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLg : finiteCoefficientL1 g=finiteCoefficientL1 (collect f) := NonnegativeMoments.absolute_l1 _
  rw [hLg] at hbase
  calc
    _ ≤ B^(2*q) * ∫ v : Fin m → Fin d → ℝ,
        (evaluate v g^((n+1)*(2*q))).trace ∂gaussianSample d m := hbound
    _ ≤ B^(2*q) * ((d : ℝ)*(4*finiteCoefficientL1 (collect f))^((n+1)*(2*q))) :=
      mul_le_mul_of_nonneg_left hbase (pow_nonneg hB _)
    _ = _ := by simp only [mul_pow,pow_mul,B]; ring

private theorem norm_arity_prefactor_le_exp (j : ℕ) :
    2*((j : ℝ)+1)^2*(2 : ℝ)^j*Real.exp (85*((j : ℝ)+1)^2) ≤ Real.exp (91*((j : ℝ)+1)^2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpoly : ((j : ℝ)+1)^2 ≤ Real.exp (2*(j : ℝ)) := by
    calc
      _ ≤ (Real.exp (j : ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (j : ℝ)) 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hpow : (2 : ℝ)^j ≤ Real.exp (j : ℝ) := by
    calc
      _ ≤ (Real.exp 1)^j := pow_le_pow_left₀ (by norm_num) h2 j
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp 1*Real.exp (2*(j : ℝ))*Real.exp (j : ℝ)*Real.exp (85*((j : ℝ)+1)^2) := by
      gcongr
    _ = Real.exp (1+2*(j : ℝ)+j+85*((j : ℝ)+1)^2) := by rw [Real.exp_add,Real.exp_add,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (j : ℝ)])

/-- The full inverse dimension in norm depletion pays the arity and signed
coefficient mass.  This is uniform in D once the displayed polynomial and
quadratic-arity numerical hypotheses have been verified. -/
theorem normBacktrackCorrection_trace_moment_le_dimension_spent
    {d m D n q : ℕ} {γ A : ℝ} (hd : 0 < d) (hm : d ≤ m) (hq : 0 < q)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A)
    (hsmall : (fixedWordCoreBase (((n+1)*(2*q))*D) : ℝ)/d ≤ 1/2)
    (hexp : Real.exp (91*(((n+1 : ℕ) : ℝ)+1)^2) ≤ Real.sqrt d) :
    |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f (n+2) v^(2*q)).trace
      ∂gaussianSample d m| ≤ (d : ℝ)*((2 : ℝ)^(n+1)*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^(2*q) := by
  let L := finiteCoefficientL1 (collect f)
  let B : ℝ := (((n+2)*D:ℕ):ℝ)^2/d+(((n+2)*D:ℕ):ℝ)^2/m
  let C : ℝ := (max 1 A)^(3*D)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (d : ℝ) ≤ m := by exact_mod_cast hm
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := finiteCoefficientL1_nonneg _
  have hsep : NonnegativeMoments.Separated (collect f) := collect_reduced f
  have hvarG : leadingVariance γ (collect f)=1 := (collect_variance γ f).trans hvar
  have hsizeG : ∀ t ∈ (collect f).support, (Cactus.encode t).toShape.vertexCount ≤ D :=
    fun t ht => hsize t (collect_support f ht)
  have hL1 : finiteCoefficientL1 (collect f) ≤ A :=
    (finiteCoefficientL1_mapDomain_le _ f).trans hA
  have hcoeff := NormalizedCoefficients.l1_pow_le_budget_mul_exp hsep hγ hvarG hsizeG hL1 (n+1)
  change L^(n+1) ≤ C*Real.exp (85*(((n+1 : ℕ) : ℝ)+1)^2) at hcoeff
  have hBbound : B ≤ 2*((((n+1 : ℕ) : ℝ)+1)^2)*(D : ℝ)^2/d := by
    have hdiv : (((n+2)*D:ℕ):ℝ)^2/m ≤ (((n+2)*D:ℕ):ℝ)^2/d :=
      div_le_div_of_nonneg_left (sq_nonneg _) hdR hmR
    calc
      B ≤ ((((n+2)*D:ℕ):ℝ)^2)/d+((((n+2)*D:ℕ):ℝ)^2)/d :=
        add_le_add le_rfl hdiv
      _ = 2*((((n+2)*D:ℕ):ℝ)^2)/d := by ring
      _ = _ := by push_cast; ring
  have harity := norm_arity_prefactor_le_exp (n+1)
  have hroot : Real.sqrt (d : ℝ)/(d : ℝ)=1/Real.sqrt d := by
    apply (div_eq_div_iff hdR.ne' (Real.sqrt_pos.mpr hdR).ne').mpr
    simpa only [one_mul,← pow_two] using Real.sq_sqrt hdR.le
  have hradius : B*(4*L)^(n+1) ≤ (2 : ℝ)^(n+1)*(D : ℝ)^2/Real.sqrt d*C := by
    calc
      _ = B*((2 : ℝ)^(n+1)*2^(n+1))*L^(n+1) := by
        have hfour : (4 : ℝ)^(n+1)=(2 : ℝ)^(n+1)*2^(n+1) := by
          rw [← mul_pow]; norm_num
        rw [mul_pow,hfour]
        ring
      _ ≤ (2*((((n+1 : ℕ) : ℝ)+1)^2)*(D : ℝ)^2/d)*
          ((2 : ℝ)^(n+1)*2^(n+1))*(C*Real.exp (85*(((n+1 : ℕ) : ℝ)+1)^2)) := by
        gcongr
      _ = ((2 : ℝ)^(n+1)*(D : ℝ)^2*C) *
          (2*((((n+1 : ℕ) : ℝ)+1)^2)*(2 : ℝ)^(n+1)*
            Real.exp (85*(((n+1 : ℕ) : ℝ)+1)^2))/d := by ring
      _ ≤ ((2 : ℝ)^(n+1)*(D : ℝ)^2*C)*Real.sqrt d/d := by
        apply div_le_div_of_nonneg_right _ hdR.le
        exact mul_le_mul_of_nonneg_left (harity.trans hexp) (by positivity)
      _ = _ := by rw [mul_div_assoc,hroot]; ring
  have hb := normBacktrackCorrection_trace_moment_le_fixed_word_radius hd
    (lt_of_lt_of_le hd hm) hq hcal (by linarith : 0 ≤ γ) hγ1 f hvar hproper hsize hsmall
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hB (pow_nonneg (by positivity : 0 ≤ 4*L) _)) hradius _)
    (Nat.cast_nonneg d))

/-- Tail length zero has the actual scalar terminal correction, with the
same dimension-spent radius.  It uses no positive-length chain convention. -/
theorem terminalNormCorrection_trace_moment_le_dimension_spent
    {d m D q : ℕ} {γ A : ℝ} (hd : 0 < d) (hm : d ≤ m)
    (hroot : (2 : ℝ) ≤ Real.sqrt d) (hγ : 0 ≤ γ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) :
    |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f 1 v^(2*q)).trace
      ∂gaussianSample d m| ≤ (d : ℝ)*((D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^(2*q) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (d : ℝ) ≤ m := by exact_mod_cast hm
  have he : (∫ v : Fin m → Fin d → ℝ,
      (backtrackNormCorrection f 1 v^(2*q)).trace ∂gaussianSample d m) =
      (d : ℝ)*(normTerminalCoefficient γ f d m-1)^(2*q) := by
    simp_rw [backtrackNormCorrection_one_eq_scalar hd (lt_of_lt_of_le hd hm) hcal f]
    simp [smul_pow,Matrix.trace_smul,smul_eq_mul,mul_comm]
  have hI : (0 : ℝ) ≤ ∫ v : Fin m → Fin d → ℝ,
      (backtrackNormCorrection f 1 v^(2*q)).trace ∂gaussianSample d m := by
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg d)
      ((show Even (2*q) from ⟨q,by omega⟩).pow_nonneg _)
  rw [abs_of_nonneg hI]
  have hdiv : (D : ℝ)^2/m ≤ (D : ℝ)^2/d :=
    div_le_div_of_nonneg_left (sq_nonneg _) hdR hmR
  have hrad : (D : ℝ)^2/d+(D : ℝ)^2/m ≤ (D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D) := by
    calc
      _ ≤ (D : ℝ)^2/d+(D : ℝ)^2/d := add_le_add le_rfl hdiv
      _ = 2*(D : ℝ)^2/d := by ring
      _ ≤ Real.sqrt d*(D : ℝ)^2/d :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hroot (sq_nonneg _)) hdR.le
      _ = (D : ℝ)^2/Real.sqrt d := by
        apply (div_eq_div_iff hdR.ne' (Real.sqrt_pos.mpr hdR).ne').mpr
        calc
          Real.sqrt d*(D : ℝ)^2*Real.sqrt d = (D : ℝ)^2*(Real.sqrt d)^2 := by ring
          _ = (D : ℝ)^2*d := by rw [Real.sq_sqrt hdR.le]
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_max_left (1 : ℝ) A))
  exact (terminalNormCorrection_trace_moment_le hd (lt_of_lt_of_le hd hm)
    hγ hcal f hvar hsize).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hrad _) (Nat.cast_nonneg d))

/-- Uniform finite norm radius, including the terminal tail of length zero.
Both numerical requirements depend on actual dimensions and original cost;
neither assumes a graph-moment estimate. -/
theorem normBacktrackCorrection_trace_moment_le_dimension_spent_all_tail
    {d m D s q : ℕ} {γ A : ℝ} (hd : 0 < d) (hm : d ≤ m) (hq : 0 < q)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 1)
    (f : DerivationTree →₀ ℝ) (hvar : leadingVariance γ f=1)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A)
    (hsmall : (fixedWordCoreBase ((s*(2*q))*D) : ℝ)/d ≤ 1/2)
    (hexp : Real.exp (91*((s : ℝ)+1)^2) ≤ Real.sqrt d) :
    |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f (s+1) v^(2*q)).trace
      ∂gaussianSample d m| ≤ (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^(2*q) := by
  cases s with
  | zero =>
      have hroot : (2 : ℝ) ≤ Real.sqrt d := by
        norm_num at hexp
        have he := Real.add_one_le_exp (91 : ℝ)
        linarith
      simpa only [Nat.zero_add,pow_zero,one_mul] using
        terminalNormCorrection_trace_moment_le_dimension_spent
          (A := A) hd hm hroot (by linarith : 0 ≤ γ) hcal f hvar hsize
  | succ n =>
      exact normBacktrackCorrection_trace_moment_le_dimension_spent hd hm hq
        hcal hγ hγ1 f hvar hproper hsize hA hsmall hexp

/-- The permitted arity range supplies the quadratic exponential condition
uniformly in all graph budgets.  The total-cost polynomial size condition
remains explicit for the actual moment order. -/
theorem eventually_normBacktrackCorrection_trace_moment_le_dimension_spent_at_window
    (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ (m D s q : ℕ) (γ A : ℝ), d ≤ m → 0 < q →
      s ≤ W.cap d →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      ∀ f : DerivationTree →₀ ℝ, leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      (fixedWordCoreBase ((s*(2*q))*D) : ℝ)/d ≤ 1/2 →
      |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f (s+1) v^(2*q)).trace
        ∂gaussianSample d m| ≤ (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^(2*q) := by
  filter_upwards [W.exp_square_le_sqrt (C := 91) (by norm_num) (by norm_num),
    Filter.eventually_gt_atTop (0 : ℕ)] with d hd hd0
  intro m D s q γ A hm hq hs hcal hγ hγ1 f hvar hproper hsize hA hsmall
  apply normBacktrackCorrection_trace_moment_le_dimension_spent_all_tail hd0 hm hq
    hcal hγ hγ1 f hvar hproper hsize hA hsmall
  simpa only [Real.sqrt_eq_rpow] using hd s hs

end HorizontalJoin
end EllipsoidFitting.Graph

end

/-! ## `fixed_word_eventual` -/

section

/-!
# Uniform actual norm-tail moments at the prescribed trace order

The cost certificate is verified uniformly for all vertex budgets at most
`log d`.  The permitted tail length is eventually at most twice the actual
trace order, so the fixed-word cost polynomial fits the existing metadata
certificate.  The tail-length-zero terminal correction is included.
-/

set_option maxRecDepth 4096

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

open Quantitative

set_option exponentiation.threshold 600 in
/-- A fixed-word total-cost polynomial is bounded by a fixed polynomial of
the same pool already used by the actual sharp trace decoder. -/
theorem fixedWordCoreBase_le_trace_pool {s q D : ℕ} (hs : s ≤ 2*q) :
    fixedWordCoreBase ((s*(2*q))*D) ≤ (2*1000^300)*((2*q+1)*(D+1))^600 := by
  let P := (2*q+1)*(D+1)
  have hP : 1 ≤ P := Nat.succ_le_of_lt (by dsimp [P]; positivity)
  have hR : (s*(2*q))*D ≤ P^2 := by
    calc
      _ ≤ ((2*q)*(2*q))*D := Nat.mul_le_mul_right D (Nat.mul_le_mul_right (2*q) hs)
      _ ≤ (2*q+1)^2*(D+1)^2 := Nat.mul_le_mul (by nlinarith) (by nlinarith)
      _ = P^2 := by dsimp [P]; rw [mul_pow]
  have hR1 : (s*(2*q))*D+1 ≤ 2*P^2 := by
    have hp : 1 ≤ P^2 := one_le_pow₀ hP
    omega
  calc
    _ = 2*(500*((s*(2*q))*D+1))^300 := rfl
    _ ≤ 2*(1000*P^2)^300 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 300)
    _ = (2*1000^300)*P^600 := by
      rw [mul_pow,← pow_mul]
      exact (Nat.mul_assoc 2 (1000^300) (P^600)).symm

set_option exponentiation.threshold 600 in
/-- The precise polynomial size condition for all original factors in an
actual norm-tail moment holds uniformly over the allowed arity and budget. -/
theorem eventually_fixedWordCoreBase_norm_cost_small_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (s D : ℕ), s ≤ W.cap d →
      (D : ℝ) ≤ Real.log (d : ℝ) →
      (fixedWordCoreBase ((s*(2*sharpenedTraceOrder ε d))*D) : ℝ)/d ≤ 1/2 := by
  let B : ℕ := 2*1000^300
  have hcert := K2ScalarEnvelope.eventually_polynomial_metadata_certificate ε
    (B := (B : ℝ)) (Nat.cast_nonneg B) 600
  filter_upwards [hcert,W.le_twice_trace ε,
    eventually_gt_atTop (0 : ℕ)] with d hmeta hlen hd s D hs hD
  let P := (2*sharpenedTraceOrder ε d+1)*(D+1)
  let M : ℝ := (B : ℝ)*(P : ℝ)^600
  have hP : 1 ≤ P := Nat.succ_le_of_lt (by dsimp [P]; positivity)
  have hB : 1 ≤ B := Nat.succ_le_of_lt (by dsimp [B]; positivity)
  have hM : (1 : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast (show 1 ≤ B*P^600 from by
      simpa only [one_mul] using Nat.mul_le_mul hB (one_le_pow₀ hP))
  have hbase : (fixedWordCoreBase ((s*(2*sharpenedTraceOrder ε d))*D) : ℝ) ≤ M := by
    have hnat : fixedWordCoreBase ((s*(2*sharpenedTraceOrder ε d))*D) ≤ B*P^600 :=
      fixedWordCoreBase_le_trace_pool (D := D) (hlen s hs)
    have hcast : (fixedWordCoreBase ((s*(2*sharpenedTraceOrder ε d))*D) : ℝ) ≤
        ((B*P^600 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    change (fixedWordCoreBase ((s*(2*sharpenedTraceOrder ε d))*D) : ℝ) ≤
      (B : ℝ)*(P : ℝ)^600
    exact hcast.trans_eq ((Nat.cast_mul B (P^600)).trans
      (congrArg (fun x : ℝ => (B : ℝ)*x) (Nat.cast_pow P 600)))
  have hmeta' : (4*M)^100 ≤ (d : ℝ) := by
    simpa only [M,P,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hmeta D hD
  have hpow : 4*M ≤ (4*M)^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4*M)
      (by norm_num : 1 ≤ 100)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hdR).mpr
  linarith

end OriginalEstimatesProof.CorePhysical

namespace HorizontalJoin

open Quantitative ProperRecursion OriginalEstimatesProof.CorePhysical

/-- The actual signed, variance-one norm-sector moment is bounded uniformly
throughout the original arity and vertex-budget range, including tail zero.
There is no remaining metadata-size or finite-word-moment assumption. -/
theorem eventually_normBacktrackCorrection_trace_moment_le_uniform_radius_at_window
    (ε : ℝ) (W : SemicircleWindow) :
    ∀ᶠ d : ℕ in atTop, ∀ (m D s : ℕ) (γ A : ℝ),
      s ≤ W.cap d → (D : ℝ) ≤ Real.log (d : ℝ) →
      (m : ℝ)/(d : ℝ)^2=γ/2 → 1/4 ≤ γ → γ ≤ 1 →
      ∀ f : DerivationTree →₀ ℝ, leadingVariance γ f=1 →
      (∀ t ∈ f.support, Cactus.Proper t) →
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A →
      |∫ v : Fin m → Fin d → ℝ,
        (backtrackNormCorrection f (s+1) v^(2*sharpenedTraceOrder ε d)).trace
          ∂gaussianSample d m| ≤ (d : ℝ)*((2 : ℝ)^s*(D : ℝ)^2/Real.sqrt d*(max 1 A)^(3*D))^
          (2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_normBacktrackCorrection_trace_moment_le_dimension_spent_at_window W,
    eventually_fixedWordCoreBase_norm_cost_small_at_window ε W,
    eventually_sharpenedTraceOrder ε,eventually_ge_atTop (8 : ℕ)]
    with d hmoment hsmall horder hd8
  intro m D s γ A hs hD hcal hγ hγ1 f hvar hproper hsize hA
  have hdR : (0 : ℝ) < d := by exact_mod_cast horder.1
  have hdR8 : (8 : ℝ) ≤ d := by exact_mod_cast hd8
  have hcal' : (m : ℝ)=γ/2*(d : ℝ)^2 :=
    (div_eq_iff (pow_ne_zero 2 hdR.ne')).mp hcal
  have hγmul := mul_le_mul_of_nonneg_right hγ (sq_nonneg (d : ℝ))
  have hdprod : (0 : ℝ) ≤ (d : ℝ)*((d : ℝ)-8) :=
    mul_nonneg hdR.le (by linarith)
  have hmR : (d : ℝ) ≤ m := by nlinarith
  have hm : d ≤ m := by exact_mod_cast hmR
  exact hmoment m D s (sharpenedTraceOrder ε d) γ A hm horder.2.1 hs
    hcal hγ hγ1 f hvar hproper hsize hA (hsmall s D hs hD)

end HorizontalJoin
end EllipsoidFitting.Graph

end
