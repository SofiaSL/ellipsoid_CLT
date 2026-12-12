import proof.polynomial.vertical.recurrent.prefix_bounds

open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph CompressedLiftGram VerticalLongNormalOccupied MPInverse HorizontalMPEvolution
  OriginalEstimatesProof VerticalLongFiniteCoefficients WrapTelescope MPForcedRecurrence
  RemainingScaffold.VerticalLong.SingleHitDefect
variable {m : ℕ}

/-- Every truncated MP prefix is bounded uniformly, even when its degree exceeds the
dimension. The geometric factor is kept before summing the individual norm estimates. -/
theorem primitive_prefix_norm_uniform {G : Mat m} {γ : ℝ} (hg : 1/4≤γ) (hu : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1:Mat m)) (2*Real.sqrt γ*(1001/1000:ℝ))) (L : ℕ) :
    ‖aeval G (rawPrimitivePrefixPolynomial γ L)‖≤5120000 := by
  have hsum (n : ℕ): (∑k∈Finset.range n, ((k:ℝ)+1)*(15/16:ℝ)^k)=
      256-(16*n+256)*(15/16:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ];push_cast;ring
  unfold rawPrimitivePrefixPolynomial
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s:=Finset.range (L+1)) (fun k _=>norm_rawPrimitive_le_geometric hg hu hG k)).trans
  have he (k : ℕ) : 20000*(k+1:ℝ)*(15/16:ℝ)^k=20000*((k+1:ℝ)*(15/16:ℝ)^k) := mul_assoc _ _ _
  simp_rw [he]
  rw [←Finset.mul_sum,hsum]
  have h := mul_nonneg (show (0:ℝ)≤16*((L+1:ℕ):ℝ)+256 by positivity)
    (pow_nonneg (by norm_num : (0:ℝ)≤15/16) (L+1))
  linarith only [h]

end EllipsoidFitting.Roadmap.VerticalPolynomial
