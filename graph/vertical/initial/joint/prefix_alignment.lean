import graph.vertical.root.single
import graph.horizontal.mp_whole_terminal_bound

open Matrix Polynomial
open scoped Classical BigOperators

namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram HorizontalMPEvolution VerticalLongFiniteCoefficients
  MPForcedRecurrence MPInverse WrapTelescope
variable {d m : ℕ}

private theorem actual_initial_primitive (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (n : ℕ) :
    forcingPrimitive (sourceDerivativeInitial H v) (fun _=>0) n=
      (-1 : ℝ)^n • sourceDerivativeInitial H v :=by
  induction n with
  | zero => simp only [forcingPrimitive_zero,pow_zero,one_smul]
  | succ n ih =>
    rw [forcingPrimitive_succ,ih,pow_succ,mul_neg_one,neg_smul,zero_sub]

/-- The actual initial derivative response contains every raw prefix
mode, including its terminal mode. -/
theorem sourceDerivativeInitialRawResponse_eq_prefix (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (T : ℕ) :
    sourceDerivativeInitialRawResponse H v γ T=
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ T)
        (sourceDerivativeInitial H v) :=by
  have hsign (j : ℕ) : (-1 : ℝ)^j*(-1 : ℝ)^j=1 :=by
    rw [←mul_pow]
    norm_num
  simp only [sourceDerivativeInitialRawResponse,rawPrimitiveConvolution,actual_initial_primitive,
    map_smul,smul_smul,hsign,one_smul,rawPrimitivePrefixPolynomial,map_sum,LinearMap.sum_apply]
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect
    (fun j=>aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ j)
      (sourceDerivativeInitial H v)) (T+1)

/-- Exact alignment of the two actual initial sectors. The derivative
sector has one extra terminal raw mode, which is retained literally. -/
theorem initialJointPrefixAlignment (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (L : ℕ) :
    sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedInitialPrefix H v γ L=
      aeval (offdiagLiftConstraint v) (rawPrimitivePrefixPolynomial γ (L+1))
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
        (sourceDerivativeInitial H v) :=by
  have hp : rawPrimitivePrefixPolynomial γ (L+2)=
      rawPrimitivePrefixPolynomial γ (L+1)+rawMPPrimitivePolynomial γ (L+2) :=by
    unfold rawPrimitivePrefixPolynomial
    rw [show L+2+1=(L+2)+1 by omega,Finset.sum_range_succ]
  rw [sourceDerivativeInitialRawResponse_eq_prefix,hp]
  simp only [rootSingleCombinedInitialPrefix,map_add,LinearMap.add_apply]
  abel

/-- The common actual prefix has three adjacent finite inverse modes;
the separate terminal raw mode remains present at the same cutoff. -/
theorem initialJointPrefixAlignment_adjacent_inverse (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (hγ : γ≠1) (L : ℕ) (hL : 1≤ L) :
    sourceDerivativeInitialRawResponse H v γ (L+2)+rootSingleCombinedInitialPrefix H v γ L=
      aeval (offdiagLiftConstraint v)
        ((1/(1-γ)^2) • (mpInversePolynomial γ (L+1)-
          (2*γ) • mpInversePolynomial γ L+γ^2 • mpInversePolynomial γ (L-1)))
        (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
        (sourceDerivativeInitial H v) :=by
  rw [initialJointPrefixAlignment]
  have hp :=sum_rawMPPrimitivePolynomial_range_eq_adjacent_inverse γ hγ (L+2) (by omega)
  have h1 : L+2-1=L+1 :=by omega
  have h2 : L+2-2=L :=by omega
  have h3 : L+2-3=L-1 :=by omega
  simpa only [rawPrimitivePrefixPolynomial,h1,h2,h3] using
    congrArg (fun P : ℝ[X]=>aeval (offdiagLiftConstraint v) P
      (sourceDerivativeInitial H v+rootSingleCombinedInitial H v)+
      aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
        (sourceDerivativeInitial H v)) hp

end EllipsoidFitting.Graph.VerticalLongNormalOccupied
