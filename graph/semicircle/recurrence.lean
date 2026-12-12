import graph.unrestricted_wick_pairing_count
import Mathlib.Analysis.Complex.ExponentialBounds
import definitions
import graph.product_gaussian_polynomial_ibp
import graph.chain_reversal

/-!
# Recurrence

This module collects the following parts, each in its own section:

- `centering_dimension`: +# Dimension absorption at the actual trace order
- `error`: Algebra and integrability of the semicircle residual
- `recurrence`: The exact semicircle residual as a collision convolution
-/

/-! ## `centering_dimension` -/

section

/-!+# Dimension absorption at the actual trace order

The extra dimension in the elementary norm-based centering estimate is
absorbed by a constant in its moment radius at logarithmic trace order.+-/

open Filter Topology

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative

theorem dimension_add_one_le_two_pow {d k : ℕ} (hd : 2 ≤ d)
    (hk : 3 * Real.log (d : ℝ) ≤ (k : ℝ)) :
    (d : ℝ) + 1 ≤ (2 : ℝ)^k := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hl2 : (2 : ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : 2*Real.log (d : ℝ) ≤ (k : ℝ)*Real.log 2 := by
    have ha := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 3*Real.log (d : ℝ))
    have hb := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ Real.log 2)
    nlinarith
  have hpow : (d : ℝ)^2 ≤ (2 : ℝ)^k := by
    have hh := Real.exp_le_exp.mpr he
    have hleft : Real.exp (2*Real.log (d : ℝ)) = (d : ℝ)^2 := by
      calc
        _ = Real.exp (Real.log (d : ℝ))^2 := Real.exp_nat_mul _ 2
        _ = _ := by rw [Real.exp_log hd0]
    rw [hleft] at hh
    simpa only [Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ)<2)] using hh
  exact (by nlinarith : (d : ℝ)+1 ≤ (d : ℝ)^2).trans hpow

theorem eventually_sharpenedTraceOrder_dimension (ε : ℝ) :
    ∀ᶠ d : ℕ in atTop,
      0 < sharpenedTraceOrder ε d ∧
      (d : ℝ)+1 ≤ (2 : ℝ)^(2*sharpenedTraceOrder ε d) := by
  filter_upwards [eventually_sharpenedTraceOrder ε,
    (eventually_ge_atTop 2 : ∀ᶠ d : ℕ in atTop, 2 ≤ d)] with d ho hd
  refine ⟨ho.2.1,dimension_add_one_le_two_pow hd ?_⟩
  have hlog : 0 ≤ Real.log (d : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hm := mul_le_mul_of_nonneg_left ho.2.2.2.1
    (Nat.cast_nonneg (sharpenedTraceOrder ε d))
  have hh := ho.2.2.2.2
  push_cast
  nlinarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `error` -/

section

/-!
# Algebra and integrability of the semicircle residual

Reversing the chain of graph factors proves symmetry for arbitrary signed
coefficient vectors. The actual Chebyshev residual and its centered version
are polynomial functions of the sample, hence all trace moments are integrable.
These facts require no probabilistic graph-estimate assumption.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial Filter Topology
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

noncomputable def semicircleError {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 j) -
    evaluateFramed v (properHorizontalChain f j)

noncomputable def semicircleBias (d m : ℕ) (f : DerivationTree →₀ ℝ) (j : ℕ) : Mat d :=
  fun i k => ∫ v, semicircleError f j v i k ∂gaussianSample d m

noncomputable def centeredSemicircleError {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  semicircleError f j v - semicircleBias d m f j

theorem semicircleError_decomposition {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) :
    semicircleError f j v = centeredSemicircleError f j v + semicircleBias d m f j := by
  simp [centeredSemicircleError]

private theorem chain_matrix_reverse {d m : ℕ} (ts : List DerivationTree)
    (v : Fin m → Fin d → ℝ) :
    ((FramedShape.chain (ts.map Cactus.encode)).toShape.matrix v)ᵀ =
      (FramedShape.chain (ts.reverse.map Cactus.encode)).toShape.matrix v := by
  by_cases hts : ts = []
  · subst ts
    exact (BipartiteShape.matrix_isSymm _
      ((FramedShape.chain []).transposeIso (by intro s; rfl)) v).eq
  · have he := (SquareTree.chainReverseFirstPortIso (ts.map SquareTree.expand)
        (by simpa using hts)).iso.matrix_eq v
    rw [BipartiteShape.matrix_transpose] at he
    simpa only [SquareTree.chainFrame, SquareTree.encodeList_eq_map, List.map_map,
      Function.comp_def, SquareTree.encode_expand, List.map_reverse] using he

private theorem ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.rev]
    omega

theorem evaluateFramed_horizontal_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) :
    (evaluateFramed v (properHorizontalChain f j)).IsSymm := by
  let e : (Fin j → f.support) ≃ (Fin j → f.support) :=
    { toFun := fun t i => t i.rev
      invFun := fun t i => t i.rev
      left_inv := by intro t; funext i; simp
      right_inv := by intro t; funext i; simp }
  change (evaluateFramed v (properHorizontalChain f j))ᵀ = _
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single, Matrix.transpose_sum, Matrix.transpose_smul]
  apply Fintype.sum_equiv e
  intro children
  have hprod : (∏ i : Fin j, f (children i).val) = ∏ i : Fin j, f (children i.rev).val := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    simp
  have hrev : (List.ofFn (fun i => Cactus.encode (children i).val)).reverse =
      List.ofFn (fun i => Cactus.encode (children i.rev).val) := (ofFn_rev _).symm
  have hmat := chain_matrix_reverse (List.ofFn (fun i => (children i).val)) v
  simp only [List.map_ofFn, List.map_reverse, Function.comp_def] at hmat
  dsimp [e]
  rw [hprod, hmat, hrev]

theorem evaluateFramed_isPolyFn {d m : ℕ} (H : FramedCombination) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => evaluateFramed v H i k) := by
  simp only [evaluateFramed, Finsupp.linearCombination_apply, Finsupp.sum,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum _ fun t _ => (t.toShape.matrix_isPolyFn i k).smul (H t)

theorem matrix_aeval_isPolyFn {d m : ℕ} {Y : (Fin m → Fin d → ℝ) → Mat d}
    (hY : ∀ i k, IsPolyFn (fun v => Y v i k)) (p : ℝ[X]) (i k : Fin d) :
    IsPolyFn (fun v => aeval (Y v) p i k) := by
  simp only [Polynomial.aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact IsPolyFn.sum _ fun l _ => (IsPolyFn.matrix_pow hY l i k).smul (p.coeff l)

theorem matrix_aeval_isSymm {d : ℕ} {Y : Mat d} (hY : Y.IsSymm) (p : ℝ[X]) :
    (aeval Y p).IsSymm := by
  change (aeval Y p)ᵀ = _
  rw [Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.transpose_smul, (hY.pow l).eq]

theorem semicircleError_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : (semicircleError f j v).IsSymm :=
  (matrix_aeval_isSymm (evaluate_isSymm f v) _).sub (evaluateFramed_horizontal_isSymm f j v)

theorem semicircleBias_isSymm (d m : ℕ) (f : DerivationTree →₀ ℝ) (j : ℕ) :
    (semicircleBias d m f j).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i k
  unfold semicircleBias
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v => (semicircleError_isSymm f j v).apply _ _

theorem centeredSemicircleError_isSymm {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (v : Fin m → Fin d → ℝ) : (centeredSemicircleError f j v).IsSymm :=
  (semicircleError_isSymm f j v).sub (semicircleBias_isSymm d m f j)

theorem semicircleError_isPolyFn {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ) (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => semicircleError f j v i k) := by
  simpa only [semicircleError, Matrix.sub_apply, sub_eq_add_neg, neg_mul, one_mul] using
    (matrix_aeval_isPolyFn (evaluate_isPolyFn f) (varianceChebyshev 1 j) i k).add
      ((evaluateFramed_isPolyFn (properHorizontalChain f j) i k).smul (-1))

theorem centeredSemicircleError_isPolyFn {d m : ℕ} (f : DerivationTree →₀ ℝ) (j : ℕ)
    (i k : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => centeredSemicircleError f j v i k) := by
  simpa only [centeredSemicircleError, Matrix.sub_apply, sub_eq_add_neg, neg_mul, one_mul] using
    (semicircleError_isPolyFn f j i k).add
      ((IsPolyFn.const (semicircleBias d m f j i k)).smul (-1))

theorem centeredSemicircleError_trace_integrable {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j k : ℕ) : Integrable
      (fun v : Fin m → Fin d → ℝ => (centeredSemicircleError f j v ^ k).trace)
      (gaussianSample d m) :=
  (IsPolyFn.trace_pow (centeredSemicircleError_isPolyFn f j) k).integrable

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `recurrence` -/

section

/-!
# The exact semicircle residual as a collision convolution

The zero level of the recurrence is the identity matrix. It must be specified
separately: the raw empty injective horizontal graph has two distinct boundary
vertices and does not evaluate to the identity. Positive levels below are the
actual proper horizontal chains from the graph construction.

No collision estimate is assumed in the identities. The final norm transfer
has explicit operator-norm hypotheses on the full collision matrices, which
can be nonsymmetric. Its conclusion is a quadratic-form bound on the genuine
symmetric semicircle residual.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open Quantitative ProperRecursion

theorem evaluateFramed_horizontal_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    evaluateFramed v (properHorizontalChain f 1) = evaluate v f := by
  classical
  simp only [properHorizontalChain, map_sum, evaluateFramed,
    Finsupp.linearCombination_single]
  calc
    _ = ∑ t : f.support, f t.val • (Cactus.encode t.val).toShape.matrix v := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) f.support)
      intro children
      simp [List.ofFn_succ, FramedShape.chain, Equiv.funUnique, Equiv.piUnique]
    _ = _ := by
      simp only [evaluate, Finsupp.linearCombination_apply, Finsupp.sum]
      simpa only [Finset.univ_eq_attach] using
        f.support.sum_attach (fun t => f t • (Cactus.encode t).toShape.matrix v)

/-- The identity at arity zero, and the actual injective horizontal chain at
every positive arity. -/
noncomputable def horizontalRecurrenceLevel {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if j = 0 then 1 else evaluateFramed v (properHorizontalChain f j)

@[simp] theorem horizontalRecurrenceLevel_zero {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : horizontalRecurrenceLevel f 0 v = 1 := by
  simp [horizontalRecurrenceLevel]

@[simp] theorem horizontalRecurrenceLevel_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : horizontalRecurrenceLevel f 1 v = evaluate v f := by
  simp [horizontalRecurrenceLevel, evaluateFramed_horizontal_one]

theorem horizontalRecurrenceLevel_pos {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    horizontalRecurrenceLevel f j v = evaluateFramed v (properHorizontalChain f j) := by
  simp [horizontalRecurrenceLevel, Nat.ne_of_gt hj]

/-- The complete algebraic collision at a positive step, including the isolated
backtracking, nonbacktracking, and merged-boundary contributions. -/
noncomputable def semicircleCollision {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  evaluate v f * horizontalRecurrenceLevel f s v -
    horizontalRecurrenceLevel f (s + 1) v - horizontalRecurrenceLevel f (s - 1) v

theorem semicircleCollision_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    semicircleCollision f 1 v = evaluate v f ^ 2 -
      evaluateFramed v (properHorizontalChain f 2) - 1 := by
  simp [semicircleCollision, horizontalRecurrenceLevel, evaluateFramed_horizontal_one, pow_two]

/-- The corrected residual has zero initial levels and agrees with the requested
semicircle residual at every positive arity. -/
noncomputable def semicircleRecurrenceResidual {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (j : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  aeval (evaluate v f) (varianceChebyshev 1 j) - horizontalRecurrenceLevel f j v

@[simp] theorem semicircleRecurrenceResidual_zero {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : semicircleRecurrenceResidual f 0 v = 0 := by
  simp [semicircleRecurrenceResidual]

@[simp] theorem semicircleError_one {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : semicircleError f 1 v = 0 := by
  simp [semicircleError, evaluateFramed_horizontal_one]

theorem semicircleRecurrenceResidual_pos {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    semicircleRecurrenceResidual f j v = semicircleError f j v := by
  rw [semicircleRecurrenceResidual, horizontalRecurrenceLevel_pos f hj]
  rfl

theorem horizontal_collision_recurrence {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (t : ℕ) (v : Fin m → Fin d → ℝ) :
    evaluate v f * horizontalRecurrenceLevel f (t + 1) v =
      horizontalRecurrenceLevel f (t + 2) v + horizontalRecurrenceLevel f t v +
        semicircleCollision f (t + 1) v := by
  simp only [semicircleCollision, Nat.add_sub_cancel, Nat.add_assoc]
  abel

theorem semicircleRecurrenceResidual_add_two {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (t : ℕ) (v : Fin m → Fin d → ℝ) :
    semicircleRecurrenceResidual f (t + 2) v =
      evaluate v f * semicircleRecurrenceResidual f (t + 1) v -
        semicircleRecurrenceResidual f t v + semicircleCollision f (t + 1) v := by
  simp only [semicircleRecurrenceResidual, varianceChebyshev_add_two, map_sub,
    map_mul, aeval_X, map_one, one_mul, mul_sub]
  rw [horizontal_collision_recurrence f t v]
  abel

theorem semicircleError_add_two {d m : ℕ} (f : DerivationTree →₀ ℝ)
    {t : ℕ} (ht : 0 < t) (v : Fin m → Fin d → ℝ) :
    semicircleError f (t + 2) v =
      evaluate v f * semicircleError f (t + 1) v -
        semicircleError f t v + semicircleCollision f (t + 1) v := by
  simpa only [semicircleRecurrenceResidual_pos f (by omega : 0 < t + 2),
    semicircleRecurrenceResidual_pos f (by omega : 0 < t + 1),
    semicircleRecurrenceResidual_pos f ht] using
    semicircleRecurrenceResidual_add_two f t v

/-- The exact all-arity collision sum. Its empty sums correctly give zero at
arity zero and one. Matrix factors remain in their original multiplication order. -/
theorem semicircleRecurrenceResidual_eq_collision_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) :
    semicircleRecurrenceResidual f j v =
      ∑ s ∈ Finset.Ico 1 j,
        aeval (evaluate v f) (varianceChebyshev 1 (j - 1 - s)) * semicircleCollision f s v := by
  have h := three_term_propagation (evaluate v f)
    (fun t => horizontalRecurrenceLevel f t v) (fun s => semicircleCollision f s v)
    (varianceChebyshev 1) (varianceChebyshev_zero 1) (varianceChebyshev_one 1)
    (fun t => by simp [varianceChebyshev_add_two])
    (horizontalRecurrenceLevel_zero f v) (horizontalRecurrenceLevel_one f v)
    (fun t => horizontal_collision_recurrence f t v) j
  rw [semicircleRecurrenceResidual, h]
  abel

theorem semicircleError_eq_collision_sum {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ) :
    semicircleError f j v =
      ∑ s ∈ Finset.Ico 1 j,
        aeval (evaluate v f) (varianceChebyshev 1 (j - 1 - s)) * semicircleCollision f s v := by
  rw [← semicircleRecurrenceResidual_pos f hj]
  exact semicircleRecurrenceResidual_eq_collision_sum f j v

private theorem QFBound_of_l2_norm {d : ℕ} {M : Mat d} {B : ℝ}
    (hM : M.IsSymm) (hB : ‖M‖ ≤ B) : QFBound M B := by
  by_cases hd : d = 0
  · subst d
    refine ⟨hM, ?_⟩
    intro x
    simp
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hsa : IsSelfAdjoint M := (isHermitian_iff_isSymm.mpr hM).isSelfAdjoint
  have h : QFBound (cfc (id : ℝ → ℝ) M) B :=
    QFBound_cfc hM fun x hx => by
      simpa only [id_eq, Real.norm_eq_abs] using
        (spectrum.norm_le_norm_of_mem hx).trans hB
  simpa only [cfc_id ℝ M hsa] using h

/-- A scalar polynomial bound on the spectral interval gives its true Euclidean
operator-norm bound. -/
theorem norm_aeval_le_of_QFBound {d : ℕ} {Q : Mat d} {r B : ℝ}
    (hQ : QFBound Q r) (p : ℝ[X]) (hB : 0 ≤ B)
    (hp : ∀ x ∈ Set.Icc (-r) r, |p.eval x| ≤ B) : ‖aeval Q p‖ ≤ B := by
  have hsa : IsSelfAdjoint Q := (isHermitian_iff_isSymm.mpr hQ.1).isSelfAdjoint
  rw [← cfc_polynomial p Q hsa]
  apply norm_cfc_le hB
  intro x hx
  simpa only [Real.norm_eq_abs] using hp x (spectrum_subset_Icc_of_QFBound hQ hx)

/-- Transfer actual collision operator-norm bounds through the exact convolution.
No symmetry or commutation hypothesis is imposed on an individual collision. -/
theorem semicircleError_QFBound_of_collisions {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ)
    {r : ℝ} (hQ : QFBound (evaluate v f) r) (kernel e : ℕ → ℝ)
    (hkernel : ∀ n < j, 0 ≤ kernel n ∧
      ∀ x ∈ Set.Icc (-r) r, |(varianceChebyshev 1 n).eval x| ≤ kernel n)
    (hcollision : ∀ s ∈ Finset.Ico 1 j, ‖semicircleCollision f s v‖ ≤ e s) :
    QFBound (semicircleError f j v)
      (∑ s ∈ Finset.Ico 1 j, kernel (j - 1 - s) * e s) := by
  apply QFBound_of_l2_norm (semicircleError_isSymm f j v)
  rw [semicircleError_eq_collision_sum f hj v]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro s hs
  have hs' := Finset.mem_Ico.mp hs
  have hn : j - 1 - s < j := by omega
  have hp := norm_aeval_le_of_QFBound hQ (varianceChebyshev 1 (j - 1 - s))
    (hkernel _ hn).1 (hkernel _ hn).2
  exact (norm_mul_le _ _).trans
    (mul_le_mul hp (hcollision s hs) (norm_nonneg _) (hkernel _ hn).1)

/-- The established Chebyshev growth bound makes the preceding transfer concrete
on every spectral interval `[-2R,2R]`, including thickened semicircle edges. -/
theorem semicircleError_QFBound_of_collisions_chebRatio {d m : ℕ}
    (f : DerivationTree →₀ ℝ) {j : ℕ} (hj : 0 < j) (v : Fin m → Fin d → ℝ)
    {R : ℝ} (hR : 1 ≤ R) (hQ : QFBound (evaluate v f) (2 * R)) (e : ℕ → ℝ)
    (hcollision : ∀ s ∈ Finset.Ico 1 j, ‖semicircleCollision f s v‖ ≤ e s) :
    QFBound (semicircleError f j v)
      (∑ s ∈ Finset.Ico 1 j, (j - 1 - s + 1 : ℕ) *
        chebRatio R ^ (j - 1 - s) * e s) := by
  apply semicircleError_QFBound_of_collisions f hj v hQ
    (fun n => ((n + 1 : ℕ) : ℝ) * chebRatio R ^ n) e
  · intro n _
    have hρ : 0 ≤ chebRatio R := zero_le_one.trans (one_le_chebRatio hR)
    refine ⟨by positivity, ?_⟩
    intro x hx
    have hx' : |x| ≤ 2 * Real.sqrt (1 : ℝ) * R := by
      simpa using abs_le.mpr hx
    simpa using abs_varianceChebyshev_eval_le 1 (by norm_num) n hR hx'
  · exact hcollision

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
