import graph.horizontal.space_support
import graph.centered.semicircle_trace_copies
import graph.compressed.mp_inverse_identity
import graph.mp.weighted_binomial_bound
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Matrix polynomial insertion

This module collects the following parts, each in its own section:

- `compensated_collision_trace`: Exact ordered trace expansion into the three compensated sectors
- `compensated_collision_prefix_words`: Original supported words in each compensated Chebyshev prefix
- `matrix_polynomial_insertion`: Exact noncommuting polynomial insertion. The direction M remains between the left and right matrix powers; no commuting-direction rule is used.
-/

/-! ## `compensated_collision_trace` -/

section

/-!
# Exact ordered trace expansion into the three compensated sectors

Each term keeps its original collision step, sector, and Chebyshev
multiplier. The norm sector contains the finite correction against the
previous recurrence level. No triangle or moment bound is assumed.
-/

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion HorizontalJoin

noncomputable def compensatedCollisionSector {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (s : ℕ) (r : Fin 3) (v : Fin m → Fin d → ℝ) : Mat d :=
  if r=0 then nonbacktrackingCollisionLevel f s v
  else if r=1 then centeredBacktrackLevel f s v
  else backtrackNormCorrection f s v

theorem sum_compensatedCollisionSector {d m s : ℕ}
    (f : DerivationTree →₀ ℝ) (hs : 0 < s) (v : Fin m → Fin d → ℝ) :
    (∑ r : Fin 3,compensatedCollisionSector f s r v) = semicircleCollision f s v := by
  rw [semicircleCollision_eq_three_sectors f hs]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,compensatedCollisionSector]
  norm_num
  abel

abbrev CompensatedCollisionChoice (j : ℕ) := (Finset.Ico 1 j) × Fin 3

noncomputable def compensatedCollisionTerm {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (c : CompensatedCollisionChoice j)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 (j-1-c.1.val))*
    compensatedCollisionSector f c.1.val c.2 v

theorem semicircleError_eq_compensated_choices {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    semicircleError f j v =
      ∑ c : CompensatedCollisionChoice j,compensatedCollisionTerm f j c v := by
  rw [semicircleError_eq_collision_sum f hj]
  simp only [Fintype.sum_prod_type,compensatedCollisionTerm,← Finset.mul_sum]
  have hsector (s : Finset.Ico 1 j) :
      (∑ r : Fin 3,compensatedCollisionSector f s.val r v) = semicircleCollision f s.val v :=
    sum_compensatedCollisionSector f (by
      have hh := (Finset.mem_Ico.mp s.property).1
      omega) v
  simp_rw [hsector]
  symm
  simpa only [Finset.univ_eq_attach] using
    (Finset.Ico 1 j).sum_attach (fun s =>
      aeval (evaluate v f) (varianceChebyshev 1 (j-1-s))*semicircleCollision f s v)

/-- Literal ordered expansion of the entire uncentered residual trace.
Each residual copy independently chooses one of the three actual sectors. -/
theorem trace_semicircleError_pow_eq_compensated_choices {d m j k : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    (semicircleError f j v^k).trace =
      ∑ choices : Fin k → CompensatedCollisionChoice j,
        (List.ofFn (fun i => compensatedCollisionTerm f j (choices i) v)).prod.trace := by
  let : ∀ _ : Fin k, Fintype (CompensatedCollisionChoice j) := fun _ => inferInstance
  have hh := matrixProduct_sum (fun _ : Fin k => CompensatedCollisionChoice j)
    (fun _ c => compensatedCollisionTerm f j c v)
  rw [← semicircleError_eq_compensated_choices f hj v] at hh
  simpa only [List.ofFn_const,List.prod_replicate,Matrix.trace_sum] using
    congrArg Matrix.trace hh

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `compensated_collision_prefix_words` -/

section

/-!
# Original supported words in each compensated Chebyshev prefix

All prefix degrees and all ordered original graph words are kept, with their
signed polynomial and graph coefficients. Combined with the actual three
sector expansion this is an exact finite expansion of the whole residual
trace, before original-label or Wick regrouping.
-/

open Matrix Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion HorizontalJoin

abbrev PolynomialWordChoice (f : DerivationTree →₀ ℝ) (P : ℝ[X]) :=
  Σ a : Fin (P.natDegree+1), Fin a.val → f.support

noncomputable def polynomialWordCoefficient (f : DerivationTree →₀ ℝ) (P : ℝ[X])
    (c : PolynomialWordChoice f P) : ℝ := P.coeff c.1.val * ∏ i,f (c.2 i).val

theorem aeval_evaluate_eq_original_word_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (P : ℝ[X]) (v : Fin m → Fin d → ℝ) :
    aeval (evaluate v f) P=
      ∑ c : PolynomialWordChoice f P,
        polynomialWordCoefficient f P c • TraceWords.matrixWord v f c.2 := by
  rw [Fintype.sum_sigma,aeval_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [TraceWords.evaluate_pow_eq_wordSum,Finset.smul_sum]
  simp only [polynomialWordCoefficient,smul_smul]

noncomputable def compensatedPrefixPolynomial (j : ℕ)
    (c : CompensatedCollisionChoice j) : ℝ[X] :=
  varianceChebyshev 1 (j-1-c.1.val)

abbrev CompensatedPrefixChoice (f : DerivationTree →₀ ℝ) (j : ℕ)
    (c : CompensatedCollisionChoice j) := PolynomialWordChoice f (compensatedPrefixPolynomial j c)

noncomputable def prefixedOriginalSectorWord {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (c : CompensatedCollisionChoice j)
    (a : CompensatedPrefixChoice f j c) (v : Fin m → Fin d → ℝ) : Mat d :=
  TraceWords.matrixWord v f a.2 * compensatedCollisionSector f c.1.val c.2 v

theorem compensatedCollisionTerm_eq_original_prefix_words {d m j : ℕ}
    (f : DerivationTree →₀ ℝ) (c : CompensatedCollisionChoice j)
    (v : Fin m → Fin d → ℝ) :
    compensatedCollisionTerm f j c v=
      ∑ a : CompensatedPrefixChoice f j c,
        polynomialWordCoefficient f (compensatedPrefixPolynomial j c) a •
          prefixedOriginalSectorWord f c a v := by
  change aeval (evaluate v f) (compensatedPrefixPolynomial j c) *
    compensatedCollisionSector f c.1.val c.2 v=_
  rw [aeval_evaluate_eq_original_word_sum,Finset.sum_mul]
  simp only [smul_mul_assoc,prefixedOriginalSectorWord]

/-- Each residual copy chooses its actual collision sector, its prefix
degree, and its ordered supported prefix word. The coefficient product is
kept signed and the multiplication order is literal. -/
theorem trace_semicircleError_pow_eq_original_prefix_choices {d m j k : ℕ}
    (f : DerivationTree →₀ ℝ) (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    (semicircleError f j v^k).trace=
      ∑ c : Fin k → CompensatedCollisionChoice j,
        ∑ a : ∀ i,CompensatedPrefixChoice f j (c i),
          (∏ i,polynomialWordCoefficient f (compensatedPrefixPolynomial j (c i)) (a i)) *
            (List.ofFn (fun i => prefixedOriginalSectorWord f (c i) (a i) v)).prod.trace := by
  rw [trace_semicircleError_pow_eq_compensated_choices f hj]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [compensatedCollisionTerm_eq_original_prefix_words]
  rw [matrixProduct_sum,Matrix.trace_sum]
  simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `matrix_polynomial_insertion` -/

section

/-! Exact noncommuting polynomial insertion. The direction M remains
between the left and right matrix powers; no commuting-direction rule is used. -/
open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion
variable {d : ℕ}

noncomputable def insertionWord (G : Mat d) (n : ℕ) : Mat d →ₗ[ℝ] Mat d where
  toFun M := ∑r∈Finset.range n,G^r*M*G^(n-1-r)
  map_add' M N := by simp only [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [mul_smul_comm,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]

@[simp] theorem insertionWord_apply (G M : Mat d) (n : ℕ) :
    insertionWord G n M=∑r∈Finset.range n,G^r*M*G^(n-1-r) := rfl

@[simp] theorem insertionWord_zero (G : Mat d) : insertionWord G 0=0 := by
  ext M i j
  simp only [insertionWord_apply,Finset.sum_range_zero,LinearMap.zero_apply]

theorem insertionWord_succ (G M : Mat d) (n : ℕ) :
    insertionWord G (n+1) M=M*G^n+G*insertionWord G n M := by
  simp only [insertionWord_apply]
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,one_mul]
  have hs : (∑r∈Finset.range n,G^(r+1)*M*G^(n-(r+1)))=
      ∑r∈Finset.range n,G*(G^r*M*G^(n-1-r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have he : n-(r+1)=n-1-r := by omega
    simp only [pow_succ',he,mul_assoc]
  rw [hs,←Finset.mul_sum]
  exact add_comm _ _

/-- A linear map in the polynomial whose values are linear maps in M.
This simultaneously proves both linearities on the actual coefficient word. -/
noncomputable def matrixInsertion (G : Mat d) : ℝ[X] →ₗ[ℝ] (Mat d →ₗ[ℝ] Mat d) where
  toFun p := p.sum (fun n a => a • insertionWord G n)
  map_add' p q := by
    exact Polynomial.sum_add_index p q _ (fun n=>by simp) (fun n a b=>add_smul a b _)
  map_smul' c p := by
    change (c • p).sum (fun n a => a • insertionWord G n)=
      c • p.sum (fun n a => a • insertionWord G n)
    rw [Polynomial.sum_smul_index p c _ (fun n=>by simp)]
    simp only [Polynomial.smul_sum,smul_smul]

theorem matrixInsertion_apply (G M : Mat d) (p : ℝ[X]) :
    matrixInsertion G p M=p.sum (fun n a => a • insertionWord G n M) := by
  change (p.sum (fun n a => a • insertionWord G n)) M=_
  simp only [Polynomial.sum_def,LinearMap.sum_apply,LinearMap.smul_apply]

@[simp] theorem matrixInsertion_monomial (G : Mat d) (n : ℕ) (a : ℝ) :
    matrixInsertion G (monomial n a)=a • insertionWord G n := by
  change (monomial n a).sum (fun n a => a • insertionWord G n)=_
  exact Polynomial.sum_monomial_index a _ (by simp)

@[simp] theorem matrixInsertion_C (G : Mat d) (a : ℝ) : matrixInsertion G (C a)=0 := by
  change (C a).sum (fun n a => a • insertionWord G n)=0
  rw [Polynomial.sum_C_index (by simp)]
  simp only [insertionWord_zero,smul_zero]

@[simp] theorem matrixInsertion_one (G : Mat d) : matrixInsertion G 1=0 := by
  simpa only [Polynomial.C_1] using matrixInsertion_C G 1

theorem matrixInsertion_C_mul (G : Mat d) (a : ℝ) (p : ℝ[X]) :
    matrixInsertion G (C a*p)=a • matrixInsertion G p := by
  rw [←Polynomial.smul_eq_C_mul,map_smul]

@[simp] theorem matrixInsertion_X_pow (G : Mat d) (n : ℕ) :
    matrixInsertion G (X^n)=insertionWord G n := by
  rw [Polynomial.X_pow_eq_monomial,matrixInsertion_monomial,one_smul]

@[simp] theorem matrixInsertion_X (G M : Mat d) : matrixInsertion G X M=M := by
  rw [←pow_one (X : ℝ[X]),matrixInsertion_X_pow]
  simp only [insertionWord_apply,Finset.sum_range_one,Nat.sub_self,Nat.zero_sub,
    pow_zero,one_mul,mul_one]

theorem matrixInsertion_add_polynomial (G M : Mat d) (p q : ℝ[X]) :
    matrixInsertion G (p+q) M=matrixInsertion G p M+matrixInsertion G q M := by
  simp only [map_add,LinearMap.add_apply]

theorem matrixInsertion_add_direction (G M N : Mat d) (p : ℝ[X]) :
    matrixInsertion G p (M+N)=matrixInsertion G p M+matrixInsertion G p N :=
  (matrixInsertion G p).map_add M N

theorem matrixInsertion_smul_direction (G M : Mat d) (p : ℝ[X]) (a : ℝ) :
    matrixInsertion G p (a • M)=a • matrixInsertion G p M :=
  (matrixInsertion G p).map_smul a M

/-- The genuine coefficient word, including zero constant mode. -/
theorem matrixInsertion_coefficient_sum (G M : Mat d) (p : ℝ[X]) :
    matrixInsertion G p M=∑n∈Finset.range (p.natDegree+1),p.coeff n • insertionWord G n M := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,LinearMap.sum_apply,matrixInsertion_C_mul,
    LinearMap.smul_apply,matrixInsertion_X_pow]

theorem matrixInsertion_coefficient_word_sum (G M : Mat d) (p : ℝ[X]) :
    matrixInsertion G p M=∑n∈Finset.range (p.natDegree+1),
      p.coeff n • (∑r∈Finset.range n,G^r*M*G^(n-1-r)) := by
  simp only [matrixInsertion_coefficient_sum,insertionWord_apply]

/-- This is the noncommuting Xp rule: M p(G) is on the LEFT of the
direction, and G multiplies the inserted response on its actual side. -/
theorem matrixInsertion_X_mul (G M : Mat d) (p : ℝ[X]) :
    matrixInsertion G (X*p) M=M*aeval G p+G*matrixInsertion G p M := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [mul_add,map_add,LinearMap.add_apply,ihp,ihq]
      abel
  | monomial n a =>
      rw [Polynomial.X_mul_monomial,matrixInsertion_monomial,matrixInsertion_monomial]
      simp only [LinearMap.smul_apply,aeval_monomial,Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc,one_mul]
      rw [insertionWord_succ]
      simp only [smul_add,mul_smul_comm]

theorem matrixInsertion_X_sub_C_mul (G M : Mat d) (p : ℝ[X]) (a : ℝ) :
    matrixInsertion G ((X-C a)*p) M=
      M*aeval G p+(G-a • (1 : Mat d))*matrixInsertion G p M := by
  rw [sub_mul,map_sub,LinearMap.sub_apply,matrixInsertion_X_mul,matrixInsertion_C_mul]
  simp only [LinearMap.smul_apply,sub_mul,smul_mul_assoc,one_mul]
  abel

/-- Total-degree triangle, not two independent degree ranges. The
coefficient is exactly p[r+s+1]; no word with a different degree occurs. -/
theorem matrixInsertion_coefficient_triangle (G M : Mat d) (p : ℝ[X]) :
    matrixInsertion G p M=∑n∈Finset.range p.natDegree,
      ∑rs∈Finset.HasAntidiagonal.antidiagonal n,p.coeff (rs.1+rs.2+1) • (G^rs.1*M*G^rs.2) := by
  rw [matrixInsertion_coefficient_sum,Finset.sum_range_succ']
  simp only [insertionWord_zero,LinearMap.zero_apply,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [insertionWord_apply]
  simp only [Nat.add_sub_cancel,Finset.smul_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro r hr
  have hle : r  ≤  n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have he : r+(n-r)+1=n+1 := by omega
  rw [he]

end EllipsoidFitting.Graph.MPInsertion

end
