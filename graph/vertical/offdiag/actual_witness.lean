import graph.compressed.inverse_actual_residual
import graph.horizontal.mp_whole_terminal_bound

/-! # A genuine vertical witness with the exact diagonal correction

The witness retains all terminal multipliers and the actual projected
inverse-lift diagonal. Its cancellation with corrPrimal uses only the
proved offdiagonal MP window. The graph comparison is precisely the
actual collision response minus that genuine diagonal correction.
-/

open Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalMPEvolution
open CompressedLiftGram MPInverse VerticalInverse ProperRecursion WrapTelescope VerticalRawEvaluation
variable {d m : ℕ}

noncomputable def offdiagActualVerticalWitness (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) (H : Mat d) : Mat d:=
  compressedInverseCorrection v γ L H+rawMPTerminalCorrection v γ L H+
    (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v H)

 theorem offdiagActualVerticalWitness_add_corrPrimal (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (H : Mat d) :
    offdiagActualVerticalWitness v γ L H+corrPrimal v γ H=
      compressedInversePolynomialError v γ L H+rawMPTerminalCorrection v γ L H:=by
  have he:=compressedInverseCorrection_add_corrPrimal v
    (isUnit_det_of_mp_window hγ hγ1 hG)
    (GramRankOne.gramMatrix_inverse_of_offdiag_window v hγ hγ1 hG).1 γ L H
  unfold offdiagActualVerticalWitness
  linear_combination (norm := module) he

 theorem rawVerticalLeading_sub_offdiagActualVerticalWitness (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : γ≠1) (hH : H∈horizontalSpace)
    (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (L : ℕ)
    (hm : ∀ τ ∈ H.support, τ.squares + (L+2) ≤ m) :
    rawVerticalLeading v γ (L+2) H-offdiagActualVerticalWitness v γ L (evaluateFramed v H)=
      horizontalRawMPError H v γ (L+2)-
        (1-γ)⁻¹ • projPerp v (offdiagInverseLiftDiagonal v (evaluateFramed v H)):=by
  rw [rawVerticalLeading_eq_compressedInverseCorrection H v γ hγ hH hcal L hm]
  unfold offdiagActualVerticalWitness
  abel

 theorem offdiagActualVerticalWitness_qfBound (v : Fin m → Fin d → ℝ)
    {γ R η : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4) {H : Mat d}
    (hH : QFBound H R) (hR : 0≤ R) (hη : 0≤η)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ)
    (htail : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η) :
    QFBound (offdiagActualVerticalWitness v γ L H+corrPrimal v γ H)
      (η*R*(256+102408*(sampleSquaredNormSum v)^2)):=by
  have hnorm:‖aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹‖≤η:=
    (mpInversePolynomial_matrix_error hγ hγ1 hG L).2.trans htail
  have hb:=lifted_matrix_error_qfBound v hH hR hη
    (aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹)
    (fun i j=>(abs_entry_le_l2_opNorm _ i j).trans hnorm)
  have hl:QFBound (mpLiftedInverseError v γ L (offdiagGram v) H)
      (η*R*(sampleSquaredNormSum v)^2):=by
    simpa only [mpLiftedInverseError,Matrix.sub_mulVec,map_sub] using hb
  have hi:=compressedInversePolynomialError_qfBound_of_lifted v hγ1
    (mul_nonneg (mul_nonneg hη hR) (sq_nonneg _)) L H hl
  have ht:=rawMPTerminalCorrection_qfBound v hH hR hγ hγ1 hG L
  have hB:2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η:=by
    have hn:=Nat.cast_nonneg (α := ℝ) (L+2)
    have hp:=pow_nonneg (by norm_num : (0 : ℝ)≤15/16) L
    have hc:2*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L:=by
      nlinarith
    exact hc.trans htail
  have hterm:QFBound (rawMPTerminalCorrection v γ L H)
      (256*η*R*(1+400*(sampleSquaredNormSum v)^2)):=by
    apply ht.mono
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hR) (by positivity)
  rw [offdiagActualVerticalWitness_add_corrPrimal v hγ hγ1 hG]
  convert hi.add hterm using 1
  ring

 theorem mpInverseTail_sub_two_le (T : ℕ) (hT : 2≤ T) :
    200*((T-2+2 : ℕ) : ℝ)*(15/16 : ℝ)^(T-2)≤
      2*(200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T):=by
  let K:=T-2
  have hk:K+2=T:=by dsimp only [K];omega
  have hc:200*((K+2 : ℕ) : ℝ)≤2*(200*((K+4 : ℕ) : ℝ))*(15/16 : ℝ)^2:=by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hm:=mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num : (0 : ℝ)≤15/16) K)
  change 200*((K+2 : ℕ) : ℝ)*(15/16 : ℝ)^K≤_
  calc
    _≤(2*(200*((K+4 : ℕ) : ℝ))*(15/16 : ℝ)^2)*(15/16 : ℝ)^K:=hm
    _=2*(200*((K+2+2 : ℕ) : ℝ)*(15/16 : ℝ)^(K+2)):=by rw [pow_add];ring
    _=2*(200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T):=by rw [hk]

end EllipsoidFitting.Graph.HorizontalMPEvolution
