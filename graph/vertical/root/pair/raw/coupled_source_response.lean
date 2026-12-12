import graph.vertical.root.pair.weighted_aspect_reserve
import graph.horizontal.mp_signed_graph_telescope

/-! The actual triangular raw primitive response of the root-pair source.
Every signed source depth and both original endpoint multiplier levels are
retained in one exact clean-stream moment at the original source. -/
open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInverse

 theorem mpOrthogonal_natDegree_le (γ : ℝ) (n : ℕ) : (mpOrthogonal γ n).natDegree ≤ n := by
  have hx : (X - C (1 + γ) : ℝ[X]).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [mpOrthogonal_one] using hx
  | more n ih ih1 =>
    rw [mpOrthogonal_add_two]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (Nat.add_le_add hx ih1)).trans (by omega)
    · exact (natDegree_mul_le.trans (Nat.add_le_add (show (C γ : ℝ[X]).natDegree ≤ 0 by simp) ih)).trans (by omega)

 theorem mpGraphPolynomial_natDegree_le (γ : ℝ) (n : ℕ) : (mpGraphPolynomial γ n).natDegree ≤ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mpGraphPolynomial_succ]
    exact (natDegree_add_le _ _).trans (max_le (mpOrthogonal_natDegree_le γ (n+1))
      ((mpOrthogonal_natDegree_le γ n).trans (by omega)))
end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open MPInverse
 theorem rawMPPrimitivePolynomial_natDegree_le (γ : ℝ) (N : ℕ) :
    (rawMPPrimitivePolynomial γ N).natDegree ≤ N := by
  unfold rawMPPrimitivePolynomial
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_smul_le _ _).trans ((mpGraphPolynomial_natDegree_le γ k).trans
    (by have h := Finset.mem_range.mp hk; omega))
end EllipsoidFitting.Graph.HorizontalMPEvolution

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
open InitialWrapHermite OriginalEstimatesProof CompressedLiftGram MPInverse FixedSourceWalk
open HorizontalMPEvolution

noncomputable def rawRootPairSourceResponse {d m : ℕ} (σ : FramedShape) (γ : ℝ)
    (N : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  coupledSourceResponse σ N (fun r => (-1 : ℝ) ^ r.val)
    (fun r => rawMPPrimitivePolynomial γ (N - r.val)) v

 theorem rawRootPairSourceResponse_eq_sum_range {d m : ℕ}
    (σ : FramedShape) (γ : ℝ) (N : ℕ) (v : Fin m → Fin d → ℝ) :
    rawRootPairSourceResponse σ γ N v =
      ∑ r ∈ Finset.range (N+1), (-1 : ℝ)^r •
        aeval (WrapTelescope.offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-r))
          (VerticalRepeatedRowSplit.rootPairRemainder (FramedShape.stem r σ.wrap) v) := by
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ =>
    ((-1 : ℝ)^r • aeval (WrapTelescope.offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (N-r))
      (VerticalRepeatedRowSplit.rootPairRemainder (FramedShape.stem r σ.wrap) v) : Mat d)) (N+1)

 theorem rawRootPairSourceResponse_trace_isPolyFn {K d m : ℕ}
    (σ : Fin K → FramedShape) (γ : ℝ) (N : ℕ) (hK : 0 < K) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ =>
      (List.ofFn (fun b => rawRootPairSourceResponse (σ b) γ N v)).prod.trace) :=
  coupledSourceResponse_trace_isPolyFn σ (fun _ => N) (fun _ r => (-1 : ℝ)^r.val)
    (fun _ r => rawMPPrimitivePolynomial γ (N-r.val)) hK

/-- No auxiliary source-depth estimate is required: source profiles,
response coefficients and all collision signs stay under the same sum. -/
 theorem integral_rawRootPairSourceResponse_trace_eq_complete_cleanStreams {K d m : ℕ}
    (σ : Fin K → FramedShape) (hσ : ∀ b, HorizontalSpaceSupport.ProperHorizontalShape (σ b))
    (γ : ℝ) (N : ℕ) (hK : 0 < K) :
    (∫ v : Fin m → Fin d → ℝ,
      (List.ofFn (fun b => rawRootPairSourceResponse (σ b) γ N v)).prod.trace ∂gaussianSample d m) =
      ∑ r : Fin K → Fin (N + 1),
        (∏ b, (-1 : ℝ) ^ (r b).val) *
          (∑ k : Fin K → Fin 3, ∑ q : Fin K → Fin (N + 1),
            originalCollisionStreamMass σ (fun b => (r b).val) k (fun b => (q b).val)
              hσ nextIndex d m
              (fun _ _ _ => (d : ℝ)⁻¹ ^ (2 * generatedClassEdgeCount
                (stemFamily σ (fun b => (r b).val)) (fun b => (q b).val))) *
              ∏ b, mpSeriesCoefficientFunctional (rawMPPrimitivePolynomial γ (N - (r b).val))
                (gramIndependentGapWeightSeries d m *
                  (PowerSeries.X * gramIndependentGapWeightSeries d m) ^ (q b).val)) := by
  exact integral_coupledSourceResponse_trace_eq_complete_cleanStreams σ hσ (fun _ => N)
    (fun _ r => (-1 : ℝ)^r.val) (fun _ r => rawMPPrimitivePolynomial γ (N-r.val)) hK N
    (fun _ r => (rawMPPrimitivePolynomial_natDegree_le γ (N-r.val)).trans (Nat.sub_le _ _))

 theorem rawRootPairSourceResponse_response_eval_bound {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4) (N r : ℕ) (x : ℝ)
    (hx : x = 0 ∨ |x-(1+γ)| ≤ 2*Real.sqrt γ*(1001/1000 : ℝ)) :
    |(rawMPPrimitivePolynomial γ (N-r)).eval x| ≤ 17440 :=
  rawMPPrimitivePolynomial_uniform_eval_bound hγ hγ1 hx (N-r)
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval
