import graph.coarse.compression_entropy
import graph.horizontal.source_small_failure
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Semicircle bound

This module collects the following parts, each in its own section:

- `matrix_bound`
- `moment_bound`
- `semicircle_bound`
-/

/-! ## `matrix_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem QFBound_of_entry_bound {d : ℕ} {E : Mat d} (hE : E.IsSymm)
    {B : ℝ} (hB : 0 ≤ B) (hentry : ∀ i j, |E i j| ≤ B) :
    QFBound E ((d : ℝ) ^ 2 * B) := by
  refine ⟨hE, ?_⟩
  intro x
  have hs (i : Fin d) : (x i) ^ 2 ≤ x ⬝ᵥ x := by
    simpa only [dotProduct, pow_two] using
      (Finset.single_le_sum (f := fun k => (x k) ^ 2)
        (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i))
  have hxx (i j : Fin d) : |x i * x j| ≤ x ⬝ᵥ x := by
    have hi := hs i
    have hj := hs j
    rw [abs_mul]
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  have heq : x ⬝ᵥ (E *ᵥ x) = ∑ i, ∑ j, E i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  calc
    |∑ i, ∑ j, E i j * (x i * x j)| ≤ ∑ i, ∑ j, |E i j * (x i * x j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, B * (x ⬝ᵥ x) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hentry i j) (hxx i j) (abs_nonneg _) hB
    _ = (d : ℝ) ^ 2 * B * (x ⬝ᵥ x) := by simp; ring

theorem matrix_pow_entry_bound {d : ℕ} {X : Mat d} {B : ℝ}
    (hB : 0 ≤ B) (hX : ∀ i j, |X i j| ≤ B) (k : ℕ) (i j : Fin d) :
    |(X ^ k) i j| ≤ ((d + 1 : ℝ) * (1 + B)) ^ k := by
  let D : ℝ := (d + 1 : ℝ) * (1 + B)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change |(X ^ k) i j| ≤ D ^ k
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc
      |∑ l, (X ^ k) i l * X l j| ≤ ∑ l, |(X ^ k) i l * X l j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, D ^ k * B := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact mul_le_mul (ih i l) (hX l j) (abs_nonneg _) (pow_nonneg hD k)
      _ = D ^ k * ((d : ℝ) * B) := by simp; ring
      _ ≤ D ^ k * D := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD k)
        dsimp [D]
        nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _]
      _ = D ^ (k + 1) := (pow_succ D k).symm

theorem finiteLinearCombination_entry_bound {α : Type*} {d : ℕ} (f : α →₀ ℝ)
    (E : α → Mat d) {A B : ℝ} (hB : 0 ≤ B)
    (hA : finiteCoefficientL1 f ≤ A)
    (hE : ∀ t ∈ f.support, ∀ i j, |E t i j| ≤ B) (i j : Fin d) :
    |Finsupp.linearCombination ℝ E f i j| ≤ A * B := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  calc
    |∑ t ∈ f.support, f t * E t i j| ≤ ∑ t ∈ f.support, |f t * E t i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ f.support, |f t| * B := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hE t ht i j) (abs_nonneg _)
    _ = finiteCoefficientL1 f * B := by rw [finiteCoefficientL1, Finsupp.sum, Finset.sum_mul]
    _ ≤ A * B := mul_le_mul_of_nonneg_right hA hB

theorem evaluate_entry_coarse_bound {d m D : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) {A : ℝ} (hA : finiteCoefficientL1 f ≤ A)
    (hD : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (i j : Fin d) : |evaluate v f i j| ≤ A * graphEntryEnvelope d m D v := by
  apply finiteLinearCombination_entry_bound f _ (graphEntryEnvelope_nonneg _ _ _ _) hA
  intro t ht a b
  exact matrix_entry_le_graphEntryEnvelope v _
    (fun s c => Cactus.encode_lowIndices t s c) (hD t ht) a b

theorem evaluateFramed_entry_coarse_bound {d m D : ℕ} (v : Fin m → Fin d → ℝ)
    (H : FramedCombination) {A : ℝ} (hA : finiteCoefficientL1 H ≤ A)
    (hH : ∀ τ ∈ H.support, τ.LowIndices)
    (hD : ∀ τ ∈ H.support, τ.toShape.vertexCount ≤ D)
    (i j : Fin d) : |evaluateFramed v H i j| ≤ A * graphEntryEnvelope d m D v := by
  apply finiteLinearCombination_entry_bound H _ (graphEntryEnvelope_nonneg _ _ _ _) hA
  intro τ hτ a b
  exact matrix_entry_le_graphEntryEnvelope v _ (fun s c => hH τ hτ s c) (hD τ hτ) a b

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `moment_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

noncomputable def coarseMomentBase (d m D : ℕ) (A : ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  (d + 1 : ℝ) * (1 + max 0 A * graphEntryEnvelope d m D v)

theorem coarseMomentBase_nonneg (d m D : ℕ) (A : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ coarseMomentBase d m D A v := by
  unfold coarseMomentBase
  exact mul_nonneg (by positivity)
    (add_nonneg zero_le_one (mul_nonneg (le_max_left _ _)
      (graphEntryEnvelope_nonneg d m D v)))

theorem coarseMomentBase_isPolyFn (d m D : ℕ) (A : ℝ) :
    IsPolyFn (coarseMomentBase d m D A) :=
  ((IsPolyFn.const 1).add ((graphEntryEnvelope_isPolyFn d m D).smul (max 0 A))).smul _

noncomputable def coarseMomentIntegral (d m q D : ℕ) (A : ℝ) : ℝ :=
  ∫ v, coarseMomentBase d m D A v ^ (2 * q) ∂gaussianSample d m

noncomputable def coarseMomentRadius (d m q D : ℕ) (A : ℝ) : ℝ :=
  1 + coarseMomentIntegral d m q D A

theorem coarseMomentIntegral_nonneg (d m q D : ℕ) (A : ℝ) :
    0 ≤ coarseMomentIntegral d m q D A :=
  integral_nonneg fun v => pow_nonneg (coarseMomentBase_nonneg _ _ _ _ v) _

theorem coarseMomentRadius_nonneg (d m q D : ℕ) (A : ℝ) :
    0 ≤ coarseMomentRadius d m q D A := by
  unfold coarseMomentRadius
  linarith [coarseMomentIntegral_nonneg d m q D A]

/-- A finite, uniform moment radius for every coefficient ball and every vertex budget.
The zeroth moment is handled separately, so no positive-order hypothesis is hidden here. -/
theorem coarseMoment_bound (d m q D : ℕ) (A z : ℝ)
    (f : DerivationTree →₀ ℝ)
    (hD : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (hA : finiteCoefficientL1 f ≤ A) :
    (∫ v, (evaluate v f ^ (2 * q)).trace ∂gaussianSample d m) ≤
      d * (2 * Real.sqrt (leadingVariance z f) + coarseMomentRadius d m q D A) ^ (2 * q) := by
  by_cases hq : q = 0
  · simp [hq]
  have hAp : finiteCoefficientL1 f ≤ max 0 A := hA.trans (le_max_right _ _)
  have hpoint (v : Fin m → Fin d → ℝ) :
      (evaluate v f ^ (2 * q)).trace ≤
        d * coarseMomentBase d m D A v ^ (2 * q) := by
    have hB : 0 ≤ max 0 A * graphEntryEnvelope d m D v :=
      mul_nonneg (le_max_left _ _) (graphEntryEnvelope_nonneg _ _ _ _)
    calc
      (evaluate v f ^ (2 * q)).trace ≤ |(evaluate v f ^ (2 * q)).trace| := le_abs_self _
      _ ≤ ∑ i : Fin d, |(evaluate v f ^ (2 * q)) i i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, coarseMomentBase d m D A v ^ (2 * q) := by
        apply Finset.sum_le_sum
        intro i hi
        exact matrix_pow_entry_bound hB (fun a b => evaluate_entry_coarse_bound v f hAp hD a b) _ i i
      _ = _ := by simp
  have hint := ((coarseMomentBase_isPolyFn d m D A).pow (2 * q)).integrable
  have hbound : (∫ v, (evaluate v f ^ (2 * q)).trace ∂gaussianSample d m) ≤
      d * coarseMomentIntegral d m q D A := by
    calc
      _ ≤ ∫ v, (d : ℝ) * coarseMomentBase d m D A v ^ (2 * q) ∂gaussianSample d m :=
        integral_mono (evaluate_trace_pow_integrable f _) (hint.const_mul _) hpoint
      _ = _ := integral_const_mul _ _
  have hI := coarseMomentIntegral_nonneg d m q D A
  have hR : 1 ≤ coarseMomentRadius d m q D A := by
    unfold coarseMomentRadius
    linarith
  have hIR : coarseMomentIntegral d m q D A ≤ coarseMomentRadius d m q D A := by
    unfold coarseMomentRadius
    linarith
  have hpow : coarseMomentRadius d m q D A ≤ coarseMomentRadius d m q D A ^ (2 * q) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (show 1 ≤ 2 * q by omega)
  refine hbound.trans (mul_le_mul_of_nonneg_left ((hIR.trans hpow).trans ?_) (Nat.cast_nonneg d))
  exact pow_le_pow_left₀ (coarseMomentRadius_nonneg _ _ _ _ _)
    (by linarith [Real.sqrt_nonneg (leadingVariance z f)]) _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `semicircle_bound` -/

section

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion VerticalRawEvaluation

theorem isPolyFn_measurable {d m : ℕ} {f : (Fin m → Fin d → ℝ) → ℝ}
    (hf : IsPolyFn f) : Measurable f := by
  obtain ⟨P, hP⟩ := hf
  have heq : f = fun v => MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P :=
    funext hP
  rw [heq]
  exact (MvPolynomial.continuous_eval P).measurable.comp (by fun_prop)

noncomputable def coarsePolynomialEnvelope (d m D : ℕ) (A : ℝ) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * coarseMomentBase d m D A v ^ k

theorem coarsePolynomialEnvelope_nonneg (d m D : ℕ) (A : ℝ) (p : ℝ[X])
    (v : Fin m → Fin d → ℝ) : 0 ≤ coarsePolynomialEnvelope d m D A p v := by
  exact Finset.sum_nonneg fun k hk =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (coarseMomentBase_nonneg _ _ _ _ _) _)

theorem coarsePolynomialEnvelope_isPolyFn (d m D : ℕ) (A : ℝ) (p : ℝ[X]) :
    IsPolyFn (coarsePolynomialEnvelope d m D A p) :=
  IsPolyFn.sum _ fun k _ => ((coarseMomentBase_isPolyFn d m D A).pow k).smul _

theorem aeval_entry_coarse_bound {d m D : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) {A : ℝ} (hA : finiteCoefficientL1 f ≤ A)
    (hD : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (p : ℝ[X]) (i j : Fin d) :
    |aeval (evaluate v f) p i j| ≤ coarsePolynomialEnvelope d m D A p v := by
  have hAp := hA.trans (le_max_right (0 : ℝ) A)
  have hB : 0 ≤ max 0 A * graphEntryEnvelope d m D v :=
    mul_nonneg (le_max_left _ _) (graphEntryEnvelope_nonneg _ _ _ _)
  simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    |∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (evaluate v f ^ k) i j| ≤
        ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k * (evaluate v f ^ k) i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ coarsePolynomialEnvelope d m D A p v := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (matrix_pow_entry_bound hB (fun a b => evaluate_entry_coarse_bound v f hAp hD a b) _ i j)
        (abs_nonneg _)

noncomputable def coarseSCLevelEnvelope (d m D : ℕ) (A : ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  coarsePolynomialEnvelope d m D A (varianceChebyshev 1 j) v +
    max 0 A ^ j * graphEntryEnvelope d m (3 * (j * D) + 1) v

theorem coarseSCLevelEnvelope_nonneg (d m D : ℕ) (A : ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : 0 ≤ coarseSCLevelEnvelope d m D A j v :=
  add_nonneg (coarsePolynomialEnvelope_nonneg _ _ _ _ _ _)
    (mul_nonneg (pow_nonneg (le_max_left _ _) _) (graphEntryEnvelope_nonneg _ _ _ _))

theorem coarseSCLevelEnvelope_isPolyFn (d m D : ℕ) (A : ℝ) (j : ℕ) :
    IsPolyFn (coarseSCLevelEnvelope d m D A j) :=
  (coarsePolynomialEnvelope_isPolyFn _ _ _ _ _).add
    ((graphEntryEnvelope_isPolyFn _ _ _).smul _)

theorem semicircleError_entry_coarse_bound {d m D : ℕ} (v : Fin m → Fin d → ℝ)
    (f : DerivationTree →₀ ℝ) {A : ℝ} (hA : finiteCoefficientL1 f ≤ A)
    (hD : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D)
    (j : ℕ) (hj : 0 < j) (i k : Fin d) :
    |semicircleError f j v i k| ≤ coarseSCLevelEnvelope d m D A j v := by
  have hcost : ∀ t ∈ f.support, t.cost ≤ D := by
    intro t ht
    have h := hD t ht
    rw [Cactus.encode_vertexCount] at h
    omega
  have hAl : finiteCoefficientL1 (properHorizontalChain f j) ≤ max 0 A ^ j :=
    (properHorizontalChain_l1_le f j).trans
      (pow_le_pow_left₀ (finiteCoefficientL1_nonneg f) (hA.trans (le_max_right _ _)) _)
  have hlow : ∀ τ ∈ (properHorizontalChain f j).support, τ.LowIndices := by
    intro τ hτ
    obtain ⟨children, rfl⟩ := properHorizontalChain_support_exists f j τ hτ
    apply FramedShape.chain_lowIndices
    intro σ hσ
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hσ
    exact Cactus.encode_lowIndices _
  exact (abs_sub _ _).trans (add_le_add (aeval_entry_coarse_bound v f hA hD _ i k)
    (evaluateFramed_entry_coarse_bound v _ hAl hlow
      (properHorizontalChain_support_vertexCount f D hcost j hj) i k))

noncomputable def coarseSCEnvelope (d m D J : ℕ) (A : ℝ)
    (v : Fin m → Fin d → ℝ) : ℝ :=
  1 + ∑ j : Fin (J + 1), coarseSCLevelEnvelope d m D A j.val v

theorem coarseSCEnvelope_nonneg (d m D J : ℕ) (A : ℝ) (v : Fin m → Fin d → ℝ) :
    0 ≤ coarseSCEnvelope d m D J A v := by
  unfold coarseSCEnvelope
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => coarseSCLevelEnvelope_nonneg _ _ _ _ _ _)

theorem coarseSCEnvelope_isPolyFn (d m D J : ℕ) (A : ℝ) :
    IsPolyFn (coarseSCEnvelope d m D J A) :=
  (IsPolyFn.const 1).add (IsPolyFn.sum Finset.univ fun (j : Fin (J + 1)) _ =>
    coarseSCLevelEnvelope_isPolyFn d m D A j.val)

theorem coarseSCLevel_le_envelope (d m D J : ℕ) (A : ℝ) (j : ℕ) (hj : j ≤ J)
    (v : Fin m → Fin d → ℝ) :
    coarseSCLevelEnvelope d m D A j v ≤ coarseSCEnvelope d m D J A v := by
  let ji : Fin (J + 1) := ⟨j, by omega⟩
  have hsum : coarseSCLevelEnvelope d m D A ji.val v ≤
      ∑ k : Fin (J + 1), coarseSCLevelEnvelope d m D A k.val v :=
    Finset.single_le_sum (f := fun k : Fin (J + 1) => coarseSCLevelEnvelope d m D A k.val v)
      (fun k _ => coarseSCLevelEnvelope_nonneg _ _ _ _ _ _)
      (Finset.mem_univ ji)
  have hsum' : coarseSCLevelEnvelope d m D A j v ≤
      ∑ k : Fin (J + 1), coarseSCLevelEnvelope d m D A k.val v := by
    simpa only [ji] using hsum
  unfold coarseSCEnvelope
  linarith

/-- A single finite SC radius for one coefficient/vertex budget and all required arities.
The failure allowance does not depend on either budget. -/
theorem exists_coarse_semicircle_radius (d m D J : ℕ) (A : ℝ)
    (δ : ENNReal) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : DerivationTree →₀ ℝ),
      (∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ D) →
      finiteCoefficientL1 f ≤ A → ∀ j : ℕ, 0 < j → j ≤ J →
      gaussianSample d m {v | ¬ QFBound (semicircleError f j v) ((2 : ℝ) ^ j * R)} ≤ δ := by
  obtain ⟨K, hK, hprob⟩ := exists_finite_quantile (gaussianSample d m)
    (coarseSCEnvelope d m D J A) (isPolyFn_measurable (coarseSCEnvelope_isPolyFn _ _ _ _ _)) δ hδ
  let R : ℝ := (d : ℝ) ^ 2 * K
  have hR : 0 ≤ R := mul_nonneg (sq_nonneg _) (by linarith)
  refine ⟨R, hR, ?_⟩
  intro f hD hA j hj hjJ
  refine (measure_mono ?_).trans hprob
  intro v hv
  change K < coarseSCEnvelope d m D J A v
  by_contra hbad
  have hle : coarseSCEnvelope d m D J A v ≤ K := le_of_not_gt hbad
  apply hv
  have hentry (i k : Fin d) : |semicircleError f j v i k| ≤ K :=
    (semicircleError_entry_coarse_bound v f hA hD j hj i k).trans
      ((coarseSCLevel_le_envelope d m D J A j hjJ v).trans hle)
  have hbound := QFBound_of_entry_bound (semicircleError_isSymm f j v) (by linarith : 0 ≤ K) hentry
  exact hbound.mono (le_mul_of_one_le_left hR
    (one_le_pow₀ (n := j) (by norm_num : (1 : ℝ) ≤ 2)))

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
