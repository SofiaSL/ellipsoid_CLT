import graph.horizontal.varying_chain_moment_domination
import graph.norm.backtrack
import graph.small_coefficient_word_budget
import graph.sharp.variance_one_deficit_tail

/-!
# Weighted tail

This module collects the following parts, each in its own section:

- `weighted_tail_trace`: Variance-preserving moment comparison for the weighted norm tails
- `weighted_tail_radius`: A finite variance-one radius for the actual norm correction
-/

/-! ## `weighted_tail_trace` -/

section

/-!
# Variance-preserving moment comparison for the weighted norm tails

The exact depletion coefficient is bounded before taking absolute values of
the tail coefficients.  Signed coefficients are first collected by graph
isomorphism.  Injective horizontal-chain labelings are then a subset of the
ordinary original-factor matrix-product labelings.  The resulting bound uses
one genuine base-matrix trace moment at the total original-factor order; it
does not pay the coefficient L1 norm once per tail factor.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalChainMoments

open Quantitative ProperRecursion OriginalEstimatesProof

theorem finite_sum_pow_eq_words {I : Type*} [Fintype I] {d : ℕ}
    (a : I → ℝ) (A : I → Mat d) (k : ℕ) :
    (∑ t, a t • A t)^k =
      ∑ word : Fin k → I, (∏ i, a (word i)) • (List.ofFn (fun i => A (word i))).prod := by
  classical
  have hp : (∑ t, a t • A t)^k =
      (List.ofFn (fun _ : Fin k => ∑ t, a t • A t)).prod := by
    simp only [List.ofFn_const, List.prod_replicate]
  have hsum := matrixProduct_sum (fun _ : Fin k => I)
    (fun _ t => a t • A t)
  rw [hp, hsum]
  simp_rw [matrixProduct_smul]

theorem integral_finite_sum_trace_pow_eq_words {I : Type*} [Fintype I] {d m : ℕ}
    (a : I → ℝ) (A : I → (Fin m → Fin d → ℝ) → Mat d)
    (hA : ∀ t i j, IsPolyFn (fun v => A t v i j)) (k : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, ((∑ t, a t • A t v)^k).trace ∂gaussianSample d m) =
      ∑ word : Fin k → I, (∏ i, a (word i)) *
        ∫ v : Fin m → Fin d → ℝ,
          (List.ofFn (fun i => A (word i) v)).prod.trace ∂gaussianSample d m := by
  simp_rw [finite_sum_pow_eq_words, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro word _
    exact ((matrixProduct_trace_isPolyFn (fun i => A (word i))
      (fun i => hA (word i))).smul _).integrable

theorem integral_graphProduct_trace_nonneg {d m k : ℕ} (τ : Fin k → BipartiteShape) :
    0 ≤ ∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun i => (τ i).matrix v)).prod.trace ∂gaussianSample d m := by
  by_cases hk : k = 0
  · subst k
    simp
  · rw [integral_matrixProduct_trace_overlap τ (Nat.pos_of_ne_zero hk)]
    exact Finset.sum_nonneg (fun p _ => overlapWeight_nonneg d m p)

/-- Coefficientwise domination is valid after Gaussian expectation because
every literal graph-word trace moment is nonnegative. -/
theorem abs_integral_weighted_graph_sum_trace_pow_le {I : Type*} [Fintype I]
    {d m k : ℕ} (τ : I → BipartiteShape) (a c : I → ℝ) (B : ℝ)
    (_hB : 0 ≤ B) (_hc : ∀ t, 0 ≤ c t) (ha : ∀ t, |a t| ≤ B*c t) :
    |∫ v : Fin m → Fin d → ℝ,
      ((∑ t, a t • (τ t).matrix v)^k).trace ∂gaussianSample d m| ≤
      B^k * ∫ v : Fin m → Fin d → ℝ,
        ((∑ t, c t • (τ t).matrix v)^k).trace ∂gaussianSample d m := by
  classical
  let moment (word : Fin k → I) : ℝ := ∫ v : Fin m → Fin d → ℝ,
    (List.ofFn (fun i => (τ (word i)).matrix v)).prod.trace ∂gaussianSample d m
  have hm (word : Fin k → I) : 0 ≤ moment word :=
    integral_graphProduct_trace_nonneg (fun i => τ (word i))
  have hprod (word : Fin k → I) : |∏ i, a (word i)| ≤ B^k * ∏ i, c (word i) := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ i : Fin k, B*c (word i) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ha (word i))
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  rw [integral_finite_sum_trace_pow_eq_words a
    (fun t v => (τ t).matrix v) (fun t => (τ t).matrix_isPolyFn) k,
    integral_finite_sum_trace_pow_eq_words c
      (fun t v => (τ t).matrix v) (fun t => (τ t).matrix_isPolyFn) k]
  change |∑ word, (∏ i, a (word i))*moment word| ≤
    B^k * ∑ word, (∏ i, c (word i))*moment word
  calc
    _ ≤ ∑ word : Fin k → I, |(∏ i, a (word i))*moment word| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ word : Fin k → I, (B^k * ∏ i, c (word i))*moment word := by
      apply Finset.sum_le_sum
      intro word _
      rw [abs_mul, abs_of_nonneg (hm word)]
      exact mul_le_mul_of_nonneg_right (hprod word) (hm word)
    _ = _ := by simp only [mul_assoc, Finset.mul_sum]

theorem evaluate_absolute_eq_supported_sum {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    evaluate v (NonnegativeMoments.absolute f) =
      ∑ t : f.support, |f t.val| • (Cactus.encode t.val).toShape.matrix v := by
  classical
  simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum,
    NonnegativeMoments.absolute_support, NonnegativeMoments.absolute_apply]
  symm
  simpa only [Finset.univ_eq_attach] using f.support.sum_attach
    (fun t => |f t| • (Cactus.encode t).toShape.matrix v)

/-- Positive supported chain words are dominated by the ordinary base-matrix
power at exactly the same total number of original factors. -/
theorem integral_absolute_chain_sum_trace_pow_le {d m n k : ℕ}
    (f : DerivationTree →₀ ℝ) :
    (∫ v : Fin m → Fin d → ℝ,
      ((∑ tail : Fin (n+1) → f.support, (∏ i, |f (tail i).val|) •
        (FramedShape.chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v)^k).trace
        ∂gaussianSample d m) ≤
    ∫ v : Fin m → Fin d → ℝ,
      (evaluate v (NonnegativeMoments.absolute f)^((n+1)*k)).trace ∂gaussianSample d m := by
  classical
  let coeff (tail : Fin (n+1) → f.support) : ℝ := ∏ i, |f (tail i).val|
  let shape (tail : Fin (n+1) → f.support) : BipartiteShape :=
    (FramedShape.chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape
  let ordinary (tail : Fin (n+1) → f.support) (v : Fin m → Fin d → ℝ) : Mat d :=
    (List.ofFn (fun i => (Cactus.encode (tail i).val).toShape.matrix v)).prod
  have hordinary (tail : Fin (n+1) → f.support) (i j : Fin d) :
      IsPolyFn (fun v => ordinary tail v i j) :=
    matrixProduct_entry_isPolyFn
      (fun a v => (Cactus.encode (tail a).val).toShape.matrix v)
      (fun a => (Cactus.encode (tail a).val).toShape.matrix_isPolyFn) i j
  have hbase (v : Fin m → Fin d → ℝ) :
      evaluate v (NonnegativeMoments.absolute f)^(n+1) =
        ∑ tail : Fin (n+1) → f.support, coeff tail • ordinary tail v := by
    rw [evaluate_absolute_eq_supported_sum, finite_sum_pow_eq_words]
  have hpowers (v : Fin m → Fin d → ℝ) :
      evaluate v (NonnegativeMoments.absolute f)^((n+1)*k) =
        (∑ tail : Fin (n+1) → f.support, coeff tail • ordinary tail v)^k := by
    rw [pow_mul, hbase]
  simp_rw [hpowers]
  rw [integral_finite_sum_trace_pow_eq_words coeff
    (fun tail v => (shape tail).matrix v) (fun tail => (shape tail).matrix_isPolyFn) k,
    integral_finite_sum_trace_pow_eq_words coeff ordinary hordinary k]
  apply Finset.sum_le_sum
  intro word _
  apply mul_le_mul_of_nonneg_left _
    (Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun a _ => abs_nonneg _)))
  exact integral_chainProduct_trace_le
    (fun a i => Cactus.encode (word a i).val)

end HorizontalChainMoments

namespace HorizontalJoin

open Quantitative ProperRecursion FramedShape IsomorphismReduction HorizontalChainMoments

noncomputable def weightedHorizontalWord {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  wordSum f (fun ts => weight (chain (ts.map Cactus.encode)) •
    (chain (ts.map Cactus.encode)).toShape.matrix v) s

theorem weightedHorizontalWord_eq_sum {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord f weight s v =
      ∑ tail : Fin s → f.support,
        ((∏ i, f (tail i).val) * weight (chain (List.ofFn (fun i => Cactus.encode (tail i).val)))) •
          (chain (List.ofFn (fun i => Cactus.encode (tail i).val))).toShape.matrix v := by
  simp only [weightedHorizontalWord, wordSum_eq_tuple, List.map_ofFn,
    Function.comp_def, mul_smul]

theorem weightedHorizontalWord_collect {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (weight : FramedShape → ℝ)
    (hweight : ∀ (ν μ : FramedShape), BipartiteShape.Iso ν.toShape μ.toShape →
      weight ν = weight μ) (s : ℕ) (v : Fin m → Fin d → ℝ) :
    weightedHorizontalWord (collect f) weight s v = weightedHorizontalWord f weight s v := by
  classical
  simp only [weightedHorizontalWord]
  rw [collect, wordSum_mapDomain]
  apply congrArg (fun K : List DerivationTree → Mat d => wordSum f K s)
  funext ts
  simp only [List.map_map, Function.comp_def]
  let e := Classical.choice (chain_map_iso f ts)
  rw [hweight _ _ e, e.matrix_eq]

theorem backtrackNormCorrection_collect_firstTail {d m n : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hcal : (m : ℝ)/(d : ℝ)^2=γ/2)
    (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    backtrackNormCorrection (collect f) (n+2) v = backtrackNormCorrection f (n+2) v := by
  have hrepr (g : DerivationTree →₀ ℝ) :
      backtrackNormCorrection g (n+2) v =
        weightedHorizontalWord g (fun ν => normTailCoefficient γ g ν d m - 1) (n+1) v := by
    rw [backtrackNormCorrection_firstTail hd hm hcal, weightedHorizontalWord_eq_sum]
  rw [hrepr, hrepr]
  simp_rw [normTailCoefficient_collect]
  apply weightedHorizontalWord_collect
  intro ν μ e
  have hs : ν.toShape.squares = μ.toShape.squares := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.square
  have hc : ν.toShape.circles = μ.toShape.circles := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.circle
  exact congrArg (fun x : ℝ => x-1) (normTailCoefficient_congr_counts γ f hs hc d m)

/-- Arbitrary signed tail coefficients are compared after taking the exact
Gaussian graph-word moments, not by an entrywise absolute matrix inequality. -/
theorem abs_integral_weightedHorizontalWord_trace_pow_le {d m n k : ℕ}
    (f : DerivationTree →₀ ℝ) (weight : FramedShape → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hweight : ∀ tail : Fin (n+1) → f.support,
      |weight (chain (List.ofFn (fun i => Cactus.encode (tail i).val)))| ≤ B) :
    |∫ v : Fin m → Fin d → ℝ, (weightedHorizontalWord f weight (n+1) v^k).trace
      ∂gaussianSample d m| ≤
      B^k * ∫ v : Fin m → Fin d → ℝ,
        (evaluate v (NonnegativeMoments.absolute f)^((n+1)*k)).trace ∂gaussianSample d m := by
  classical
  let shape (tail : Fin (n+1) → f.support) : FramedShape :=
    chain (List.ofFn (fun i => Cactus.encode (tail i).val))
  let a (tail : Fin (n+1) → f.support) : ℝ := (∏ i, f (tail i).val)*weight (shape tail)
  let c (tail : Fin (n+1) → f.support) : ℝ := ∏ i, |f (tail i).val|
  have hcoeff (tail : Fin (n+1) → f.support) : |a tail| ≤ B*c tail := by
    dsimp [a,c]
    rw [abs_mul, Finset.abs_prod]
    calc
      _ ≤ (∏ i, |f (tail i).val|)*B :=
        mul_le_mul_of_nonneg_left (hweight tail) (Finset.prod_nonneg (fun i _ => abs_nonneg _))
      _ = _ := mul_comm _ _
  simp_rw [weightedHorizontalWord_eq_sum]
  apply (abs_integral_weighted_graph_sum_trace_pow_le (fun tail => (shape tail).toShape)
    a c B hB (fun tail => Finset.prod_nonneg (fun i _ => abs_nonneg _)) hcoeff).trans
  exact mul_le_mul_of_nonneg_left (integral_absolute_chain_sum_trace_pow_le f) (pow_nonneg hB k)

/-- The actual norm-tail correction is dominated by a base-matrix moment of
the collected absolute expansion.  That expansion has exactly the original
leading variance and no larger support or L1 budget. -/
theorem normBacktrackCorrection_trace_moment_le_base
    {d m D n q : ℕ} {γ : ℝ} (hd : 0 < d) (hm : 0 < m) (hγ : 0 ≤ γ)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hvar : leadingVariance γ f=1)
    (hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) :
    |∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f (n+2) v^(2*q)).trace
      ∂gaussianSample d m| ≤
      ((((n+2)*D:ℕ):ℝ)^2/d+(((n+2)*D:ℕ):ℝ)^2/m)^(2*q) *
        ∫ v : Fin m → Fin d → ℝ,
          (evaluate v (NonnegativeMoments.absolute (collect f))^((n+1)*(2*q))).trace
            ∂gaussianSample d m := by
  let g := collect f
  have hvarG : leadingVariance γ g=1 := (collect_variance γ f).trans hvar
  have hsizeG : ∀ t ∈ g.support, (Cactus.encode t).toShape.vertexCount ≤ D :=
    fun t ht => hsize t (collect_support f ht)
  have hrepr (v : Fin m → Fin d → ℝ) :
      backtrackNormCorrection f (n+2) v =
        weightedHorizontalWord g (fun ν => normTailCoefficient γ g ν d m - 1) (n+1) v := by
    rw [← backtrackNormCorrection_collect_firstTail hd hm hcal f]
    rw [backtrackNormCorrection_firstTail hd hm hcal, weightedHorizontalWord_eq_sum]
  simp_rw [hrepr]
  apply abs_integral_weightedHorizontalWord_trace_pow_le
  · exact add_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  · intro tail
    exact (normTailCoefficient_actual_tail_depletion hγ g hvarG hd hm
      (by omega : 0< n+1) hsizeG tail).2.2

end HorizontalJoin
end EllipsoidFitting.Graph

end

/-! ## `weighted_tail_radius` -/

section

/-!
# A finite variance-one radius for the actual norm correction

The larger original-factor trace order is explicit in the metadata hypothesis.
The intrinsic coefficient budget is used only as a finite bound.  In particular
this result makes no assertion that this radius tends to two uniformly over
all vertex budgets bounded by `log d`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open Quantitative ProperRecursion IsomorphismReduction OriginalEstimatesProof CorePhysical

end EllipsoidFitting.Graph.HorizontalJoin

end
