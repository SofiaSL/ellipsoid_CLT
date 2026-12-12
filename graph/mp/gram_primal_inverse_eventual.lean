import graph.matrix_polynomial_insertion
import graph.mp.orthogonal_window_criterion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import graph.positive.rank_one_inverse_error
import graph.mp.long_cap_label_room

/-!
# Gram primal inverse eventual

This module collects the following parts, each in its own section:

- `inverse_insertion_triangle`: Exact noncommuting MP convolution and its signed inverse triangle. The recurrence is the actual MP recurrence. No independent rectangle, commuting direction, or actual collision-family chart is assume
- `gram_primal_inverse_eventual`: A concrete long-cap primal inverse witness for the actual Gram matrix
-/

/-! ## `inverse_insertion_triangle` -/

section

/-! Exact noncommuting MP convolution and its signed inverse triangle.
The recurrence is the actual MP recurrence. No independent rectangle,
commuting direction, or actual collision-family chart is assumed. -/
open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse
variable {d : ℕ}

theorem aeval_mpOrthogonal_add_two (γ : ℝ) (G : Mat d) (n : ℕ) :
    aeval G (mpOrthogonal γ (n+2))=
      (G-(1+γ) • (1 : Mat d))*aeval G (mpOrthogonal γ (n+1))-
        γ • aeval G (mpOrthogonal γ n) := by
  rw [mpOrthogonal_add_two]
  simp only [map_sub,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul]

noncomputable def orthogonalInsertionConvolution (γ : ℝ) (G M : Mat d) (n : ℕ) : Mat d :=
  ∑r∈Finset.range (n+1),aeval G (mpOrthogonal γ r)*M*aeval G (mpOrthogonal γ (n-r))

@[simp] theorem orthogonalInsertionConvolution_zero (γ : ℝ) (G M : Mat d) :
    orthogonalInsertionConvolution γ G M 0=M := by
  simp only [orthogonalInsertionConvolution,Nat.zero_add,Finset.sum_range_one,mpOrthogonal_zero,
    map_one,one_mul,mul_one,Nat.sub_self]

theorem orthogonalInsertionConvolution_one_leading (γ : ℝ) (G M : Mat d) (n : ℕ) :
    orthogonalInsertionConvolution γ G M (n+1)=
      M*aeval G (mpOrthogonal γ (n+1))+
        ∑r∈Finset.range (n+1),aeval G (mpOrthogonal γ (r+1))*M*
          aeval G (mpOrthogonal γ (n-r)) := by
  unfold orthogonalInsertionConvolution
  rw [Finset.sum_range_succ']
  have hi (r : ℕ) : n+1-(r+1)=n-r := by omega
  simp only [hi,Nat.sub_zero,mpOrthogonal_zero,map_one,one_mul]
  exact add_comm _ _

theorem orthogonalInsertionConvolution_two_leading (γ : ℝ) (G M : Mat d) (n : ℕ) :
    orthogonalInsertionConvolution γ G M (n+2)=
      M*aeval G (mpOrthogonal γ (n+2))+
        aeval G (mpOrthogonal γ 1)*M*aeval G (mpOrthogonal γ (n+1))+
        ∑r∈Finset.range (n+1),aeval G (mpOrthogonal γ (r+2))*M*
          aeval G (mpOrthogonal γ (n-r)) := by
  rw [orthogonalInsertionConvolution_one_leading,Finset.sum_range_succ']
  have hi (r : ℕ) : n+1-(r+1)=n-r := by omega
  simp only [hi,Nat.sub_zero,Nat.add_assoc]
  abel

theorem orthogonalInsertionConvolution_add_two (γ : ℝ) (G M : Mat d) (n : ℕ) :
    orthogonalInsertionConvolution γ G M (n+2)=
      M*aeval G (mpOrthogonal γ (n+2))+
        (G-(1+γ) • (1 : Mat d))*orthogonalInsertionConvolution γ G M (n+1)-
          γ • orthogonalInsertionConvolution γ G M n := by
  have hs : (∑r∈Finset.range (n+1),aeval G (mpOrthogonal γ (r+2))*M*
      aeval G (mpOrthogonal γ (n-r)))=
      (G-(1+γ) • (1 : Mat d))*(∑r∈Finset.range (n+1),
        aeval G (mpOrthogonal γ (r+1))*M*aeval G (mpOrthogonal γ (n-r)))-
        γ • orthogonalInsertionConvolution γ G M n := by
    unfold orthogonalInsertionConvolution
    rw [Finset.mul_sum,Finset.smul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [aeval_mpOrthogonal_add_two]
    simp only [sub_mul,smul_mul_assoc,mul_assoc]
  rw [orthogonalInsertionConvolution_two_leading,hs,orthogonalInsertionConvolution_one_leading]
  simp only [mpOrthogonal_one,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,
    mul_add,mul_assoc]
  abel

theorem matrixInsertion_mpOrthogonal_add_two (γ : ℝ) (G M : Mat d) (n : ℕ) :
    matrixInsertion G (mpOrthogonal γ (n+2)) M=
      M*aeval G (mpOrthogonal γ (n+1))+
        (G-(1+γ) • (1 : Mat d))*matrixInsertion G (mpOrthogonal γ (n+1)) M-
          γ • matrixInsertion G (mpOrthogonal γ n) M := by
  rw [mpOrthogonal_add_two,map_sub,LinearMap.sub_apply,
    matrixInsertion_X_sub_C_mul,matrixInsertion_C_mul]
  simp only [LinearMap.smul_apply]

/-- Matrix-valued lift of the true divided-difference convolution.
Unlike a scalar derivative substitution, the direction stays in the middle. -/
theorem matrixInsertion_mpOrthogonal_convolution (γ : ℝ) (G M : Mat d) (n : ℕ) :
    matrixInsertion G (mpOrthogonal γ (n+1)) M=
      orthogonalInsertionConvolution γ G M n := by
  have hd1 : matrixInsertion G (mpOrthogonal γ 1) M=M := by
    simp only [mpOrthogonal_one,map_sub,matrixInsertion_X,
      matrixInsertion_C,sub_zero]
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.zero_add,orthogonalInsertionConvolution_zero] using hd1
  | one =>
      rw [show (1 : ℕ)+1=0+2 by omega,matrixInsertion_mpOrthogonal_add_two]
      simp only [Nat.zero_add,hd1,mpOrthogonal_zero,matrixInsertion_one,
        LinearMap.zero_apply,smul_zero,sub_zero]
      rw [orthogonalInsertionConvolution_one_leading γ G M 0]
      simp only [Finset.sum_range_one,Nat.zero_add,Nat.sub_self,mpOrthogonal_zero,
        map_one,mul_one,mpOrthogonal_one,map_sub,aeval_X,aeval_C,
        Algebra.algebraMap_eq_smul_one]
  | more n ih0 ih1 =>
      rw [show n+2+1=(n+1)+2 by omega,matrixInsertion_mpOrthogonal_add_two,
        ih1,ih0,orthogonalInsertionConvolution_add_two]

theorem matrixInsertion_mpOrthogonal_antidiagonal (γ : ℝ) (G M : Mat d) (n : ℕ) :
    matrixInsertion G (mpOrthogonal γ (n+1)) M=
      ∑rs∈Finset.HasAntidiagonal.antidiagonal n,aeval G (mpOrthogonal γ rs.1)*M*
        aeval G (mpOrthogonal γ rs.2) := by
  rw [matrixInsertion_mpOrthogonal_convolution,orthogonalInsertionConvolution]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun rs : ℕ×ℕ=>aeval G (mpOrthogonal γ rs.1)*M*aeval G (mpOrthogonal γ rs.2)) n).symm

private theorem insertion90_polynomial_sign (n : ℕ) :
    (-1 : ℝ[X])^n=C ((-1 : ℝ)^n) := by
  simp only [map_pow,map_neg,map_one]

/-- The constant MP mode contributes ZERO. All other modes form the
single total-degree triangle r+s+1<=L, with their original joint sign. -/
theorem matrixInsertion_mpInverse_signed_triangle (γ : ℝ) (G M : Mat d) (L : ℕ) :
    matrixInsertion G (mpInversePolynomial γ L) M=
      ∑n∈Finset.range L,(-1 : ℝ)^(n+1) •
        (∑rs∈Finset.HasAntidiagonal.antidiagonal n,aeval G (mpOrthogonal γ rs.1)*M*
          aeval G (mpOrthogonal γ rs.2)) := by
  rw [mpInversePolynomial]
  simp only [map_sum,LinearMap.sum_apply,insertion90_polynomial_sign,
    matrixInsertion_C_mul,LinearMap.smul_apply]
  rw [Finset.sum_range_succ']
  simp only [mpOrthogonal_zero,matrixInsertion_one,LinearMap.zero_apply,smul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [matrixInsertion_mpOrthogonal_antidiagonal]

theorem matrixInsertion_mpInverse_signed_total_degree (γ : ℝ) (G M : Mat d) (L : ℕ) :
    matrixInsertion G (mpInversePolynomial γ L) M=
      ∑n∈Finset.range L,∑rs∈Finset.HasAntidiagonal.antidiagonal n,
        (-1 : ℝ)^(rs.1+rs.2+1) •
          (aeval G (mpOrthogonal γ rs.1)*M*aeval G (mpOrthogonal γ rs.2)) := by
  rw [matrixInsertion_mpInverse_signed_triangle]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro rs hrs
  have he : rs.1+rs.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hrs
  rw [he]

/-- Differentiate the ACTUAL finite inverse defect. No inverse or
commuting M is assumed, and the two boundary modes keep one common sign. -/
theorem matrixInsertion_X_mpInverse_identity (γ : ℝ) (G M : Mat d) (L : ℕ) :
    M*aeval G (mpInversePolynomial γ L)+G*matrixInsertion G (mpInversePolynomial γ L) M=
      (-1 : ℝ)^L • (matrixInsertion G (mpOrthogonal γ (L+1)) M+
        γ • matrixInsertion G (mpOrthogonal γ L) M) := by
  have h := congrArg (fun p : ℝ[X]=>matrixInsertion G p M)
    (X_mul_mpInversePolynomial γ L)
  rw [matrixInsertion_X_mul] at h
  simp only [map_add,LinearMap.add_apply,matrixInsertion_one,
    zero_add,insertion90_polynomial_sign,matrixInsertion_C_mul,
    LinearMap.smul_apply] at h
  exact h

/-- Exact comparison with the TRUE inverse sandwich. This is a finite
boundary/error identity, not a claim that p_L is the inverse or that an
actual collision family has already been identified with this insertion. -/
theorem matrixInsertion_mpInverse_plus_inverse_sandwich
    (γ : ℝ) (G M : Mat d) (hG : IsUnit G.det) (L : ℕ) :
    matrixInsertion G (mpInversePolynomial γ L) M+G⁻¹*M*G⁻¹=
      G⁻¹*(M*(G⁻¹-aeval G (mpInversePolynomial γ L))+
        (-1 : ℝ)^L • (matrixInsertion G (mpOrthogonal γ (L+1)) M+
          γ • matrixInsertion G (mpOrthogonal γ L) M)) := by
  let D := matrixInsertion G (mpInversePolynomial γ L) M
  let E := (-1 : ℝ)^L • (matrixInsertion G (mpOrthogonal γ (L+1)) M+
    γ • matrixInsertion G (mpOrthogonal γ L) M)
  have h := congrArg (fun Z : Mat d=>G⁻¹*Z) (matrixInsertion_X_mpInverse_identity γ G M L)
  change G⁻¹*(M*aeval G (mpInversePolynomial γ L)+G*D)=G⁻¹*E at h
  have hc : G⁻¹*(G*D)=D := by
    rw [←mul_assoc,Matrix.nonsing_inv_mul G hG,one_mul]
  rw [mul_add,hc] at h
  have hD : D=G⁻¹*E-G⁻¹*(M*aeval G (mpInversePolynomial γ L)) := by
    apply (eq_sub_iff_add_eq).mpr
    exact (add_comm _ _).trans h
  change D+G⁻¹*M*G⁻¹=G⁻¹*(M*(G⁻¹-aeval G (mpInversePolynomial γ L))+E)
  rw [hD]
  noncomm_ring

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `gram_primal_inverse_eventual` -/

section

/-! # A concrete long-cap primal inverse witness for the actual Gram matrix

The base inverse is approximated by the explicit MP polynomial and its
matrix factors are passed through the true positive rank-one denominator.
This theorem controls the actual corrPrimal error after its actual lift.
The remaining spectral-window failure is displayed explicitly.
-/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.GramRankOne
open MPInverse VerticalInverse

variable {d m : ℕ}

noncomputable def mpGramInverseApproximation (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat m :=
  gramInverseApproximant v (aeval (traceFreeGram v) (mpInversePolynomial γ L))

noncomputable def mpGramPrimalInverseApproximation (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) :
    Mat d →ₗ[ℝ] Mat d := primalInverseApproximation v γ (mpGramInverseApproximation v γ L)

/-- The MP approximation is now transported to the actual M inverse,
including its actual positive rank-one sample-norm direction. -/
theorem mpGramInverseApproximation_error_of_window (hd : d≠0) (v : Fin m → Fin d → ℝ)
    {γ η : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) (hη : 0≤η) (hη1 : η≤1)
    (hL : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η) :
    ‖mpGramInverseApproximation v γ L-(gramMatrix v)⁻¹‖≤805*η := by
  exact gramInverseApproximant_error_of_mp_window hd v hγ hγ1 hB hη hη1 _
    ((mpInversePolynomial_matrix_error hγ hγ1 hB L).2.trans hL)

/-- This is the concrete first inverse-error bound required by the long-cap
comparison. It concerns corrPrimal for M, not an A-only surrogate. -/
theorem eventually_mpGramPrimalInverseApproximation_failure_le (κ : ℝ) (hκ : 640≤κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ R : ℝ) (H : (Fin m → Fin d → ℝ) → Mat d),
      1/4≤γ → γ≤3/4 → 0≤ R → (m : ℝ)≤(d : ℝ)^2/2 →
      gaussianSample d m {v | QFBound (H v) R ∧ ¬QFBound
        (mpGramPrimalInverseApproximation v γ (mpLongInverseCap κ d N) (H v)+corrPrimal v γ (H v))
        (51520*(1+R)/(d : ℝ)^2)}≤
        gaussianSample d m {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
          (2*Real.sqrt γ*(1001/1000 : ℝ))}+
          ENNReal.ofReal (1/(8*(d : ℝ)^2)) := by
  filter_upwards [eventually_mp_inverse_tail_at_long_cap κ hκ,eventually_ge_atTop (1 : ℕ)]
    with d hcap hd
  intro m N γ R H hγ hγ1 hR hm
  have hdpos : 0< d := by omega
  have hdR : (1 : ℝ)≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hdpos.ne'
  let L := mpLongInverseCap κ d N
  let η : ℝ := 1/(d : ℝ)^10
  have hη0 : 0≤η := by positivity
  have hη1 : η≤1 := div_le_self (by norm_num : (0 : ℝ)≤1) (one_le_pow₀ hdR)
  have htail : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L≤η := by
    have hh := hcap N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d)] at hh
    simpa only [L,η,mpLongInverseCap,one_div,Real.rpow_ofNat] using hh
  have hpoint (v : Fin m → Fin d → ℝ) (hH : QFBound (H v) R)
      (hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)))
      (he : sampleSquaredNormSum v≤4*(d : ℝ)^4) :
      QFBound (mpGramPrimalInverseApproximation v γ L (H v)+corrPrimal v γ (H v))
        (51520*(1+R)/(d : ℝ)^2) := by
    have hK := mpGramInverseApproximation_error_of_window hdpos.ne' v hγ hγ1 hB L hη0 hη1 htail
    have hb := primalInverseApproximation_qfBound_aspect_window v hγ1
      (mpGramInverseApproximation v γ L) hH hR (mul_nonneg (by norm_num) hη0)
      (fun i j => (abs_entry_le_l2_opNorm _ i j).trans hK)
    have hsq := pow_le_pow_left₀ (sampleSquaredNormSum_nonneg v) he 2
    apply hb.mono
    calc
      _ ≤ 4*(805*η)*R*(4*(d : ℝ)^4)^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 51520*R/(d : ℝ)^2 := by dsimp only [η];field_simp [hd0]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith : 51520*R≤51520*(1+R)) (sq_nonneg _)
  have hsub : {v | QFBound (H v) R ∧ ¬QFBound
      (mpGramPrimalInverseApproximation v γ (mpLongInverseCap κ d N) (H v)+corrPrimal v γ (H v))
      (51520*(1+R)/(d : ℝ)^2)} ⊆
      {v | ¬QFBound (traceFreeGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))} ∪
        {v | 4*(d : ℝ)^4< sampleSquaredNormSum v} := by
    intro v hv
    by_cases hB : QFBound (traceFreeGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ))
    · by_cases he : 4*(d : ℝ)^4< sampleSquaredNormSum v
      · exact Or.inr he
      · exact False.elim (hv.2 (hpoint v hv.1 hB (le_of_not_gt he)))
    · exact Or.inl hB
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (sampleSquaredNormSum_tail_four_dimension_four hdpos hm)))

end EllipsoidFitting.Graph.GramRankOne

end
