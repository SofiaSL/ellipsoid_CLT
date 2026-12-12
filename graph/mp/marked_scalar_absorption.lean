import graph.mp.inverse_insertion
import graph.vertical.offdiag.actual_witness
import graph.offdiag.gram.pure.detector_ratio
import graph.mp.weighted_binomial_bound

/-!
# Marked scalar absorption

This module collects the following parts, each in its own section:

- `retained_insertion_operator_transfer`: The literal retained rectangle PLUS the true insertion triangle. Only their exact matrix algebra is used: no raw collision family is identified with the insertion. The true T-2 padding factor2 is reta
- `marked_scalar_absorption`: Dimension payment for the fully resummed marked scalar envelope
-/

/-! ## `retained_insertion_operator_transfer` -/

section

/-! The literal retained rectangle PLUS the true insertion triangle.
Only their exact matrix algebra is used: no raw collision family is
identified with the insertion. The true T-2 padding factor2 is retained. -/
open Matrix Polynomial Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse CompressedLiftGram Quantitative
variable {d m : ℕ}

noncomputable def actualFeatureRetainedInsertionError
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (L : ℕ) : Mat m :=
  aeval (offdiagGram v) (mpInversePolynomial γ L)*
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*
        aeval (offdiagGram v) (mpInversePolynomial γ L)+
    matrixInsertion (offdiagGram v) (mpInversePolynomial γ L)
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)

/-- Exact difference of the actual rectangle and inverse sandwich.
No symmetry or commutation of P,B,M is required for this algebra. -/
theorem retained_sandwich_sub_inverse_sandwich (P B M : Mat m) :
    P*M*P-B*M*B=(P-B)*M*P+B*M*(P-B) := by noncomm_ring

/-- All directions and approximants are computed from the SAME sample.
The only approximation premise is on the literal polynomial/inverse pair. -/
theorem norm_actualFeatureRetainedInsertionError_le_of_mp_h2
    (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) {γ δ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ ≤ 2)
    (L : ℕ)
    (hApprox : ‖aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹‖ ≤ δ)
    (hδ1 : δ ≤ 1) :
    ‖actualFeatureRetainedInsertionError v γ L‖ ≤ 
      402*δ+50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
  let G := offdiagGram v
  let P := aeval G (mpInversePolynomial γ L)
  let B := G⁻¹
  let M := traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hApprox
  have hB : ‖B‖ ≤ 100 := norm_inverse_le_of_mp_window hγ hγ1 hG
  have hM : ‖M‖ ≤ 2 := by
    change ‖traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ‖ ≤ 2
    rw [←traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose]
    exact (norm_traceFreeDiagonalFeatureGram_le_centeredSquareGram hd v).trans hH2
  have hP : ‖P‖ ≤ 101 := by
    calc
      _=‖(P-B)+B‖ := by rw [sub_add_cancel]
      _ ≤ ‖P-B‖+‖B‖ := norm_add_le _ _
      _ ≤ δ+100 := add_le_add hApprox hB
      _ ≤ 101 := by linarith
  have hleft : ‖(P-B)*M*P‖ ≤ (δ*2)*101 := by
    calc
      _ ≤ (‖P-B‖*‖M‖)*‖P‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (δ*2)*101 := mul_le_mul
        (mul_le_mul hApprox hM (norm_nonneg _) hδ0) hP
          (norm_nonneg _) (by positivity)
  have hright : ‖B*M*(P-B)‖ ≤ (100*2)*δ := by
    calc
      _ ≤ (‖B‖*‖M‖)*‖P-B‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (100*2)*δ := mul_le_mul
        (mul_le_mul hB hM (norm_nonneg _) (by norm_num)) hApprox
          (norm_nonneg _) (by norm_num)
  have hdiff : ‖P*M*P-B*M*B‖ ≤ 402*δ := by
    rw [retained_sandwich_sub_inverse_sandwich]
    exact ((norm_add_le _ _).trans (add_le_add hleft hright)).trans_eq (by ring)
  have he : actualFeatureRetainedInsertionError v γ L=
      (P*M*P-B*M*B)+actualFeatureInsertionRemainder v γ L := by
    change P*M*P+matrixInsertion G (mpInversePolynomial γ L) M=
      (P*M*P-B*M*B)+(matrixInsertion G (mpInversePolynomial γ L) M+B*M*B)
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hdiff
    (norm_actualFeatureInsertionRemainder_le_of_mp_h2 hd v hγ hγ1 hG hH2 L))

/-- The padded inverse error is 2*d^-10, not d^-10. Combined with the
true insertion remainder d^-10 it gives exactly805*d^-10, uniformly ALL N. -/
theorem eventually_actualFeatureRetainedInsertionError_sub_two_le
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ ≤ 2 →
      ‖actualFeatureRetainedInsertionError v γ (mpLongInverseCap κ d N-2)‖ ≤ 805/(d : ℝ)^10 := by
  have hκ640 : 640 ≤ κ := by linarith
  have hlog : ∀ᶠ d : ℕ in atTop,1 ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    eventually_mp_inverse_tail_at_long_cap κ hκ640,hlog,eventually_ge_atTop (2 : ℕ)]
    with d hcubic htail hlog hd m N γ v hγ hγ1 hG hH2
  let T := mpLongInverseCap κ d N
  let L := T-2
  let δ : ℝ := 2/(d : ℝ)^10
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hT : 2 ≤ T := by
    have hceil : κ*Real.log (d : ℝ) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N (Nat.ceil (κ*Real.log (d : ℝ))))
    have hh := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ κ)
    have hlarge : (2 : ℝ) ≤ T := by nlinarith
    exact_mod_cast hlarge
  have htailT : 200*((T+2 : ℕ) : ℝ)*(15/16 : ℝ)^T ≤ 1/(d : ℝ)^10 := by
    have hh := htail N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat] at hh
    simpa only [T,mpLongInverseCap,one_div] using hh
  have htailL : 200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L ≤ δ :=
    (HorizontalMPEvolution.mpInverseTail_sub_two_le T hT).trans (by
      simpa only [δ,mul_one_div] using
        mul_le_mul_of_nonneg_left htailT (by norm_num : (0 : ℝ) ≤ 2))
  have hApprox : ‖aeval (offdiagGram v) (mpInversePolynomial γ L)-(offdiagGram v)⁻¹‖ ≤ δ :=
    (mpInversePolynomial_matrix_error hγ hγ1 hG L).2.trans htailL
  have hpow : (2 : ℝ) ≤ (d : ℝ)^10 := by
    apply hdR.trans
    simpa only [pow_one] using pow_le_pow_right₀ hd1 (by decide : 1 ≤ 10)
  have hδ1 : δ ≤ 1 := (div_le_one₀ (pow_pos hdpos 10)).mpr hpow
  have hcubicL : 50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L ≤ 1/(d : ℝ)^10 := by
    have hh := hcubic N
    rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat] at hh
    simpa only [L,T,one_div] using hh
  calc
    _ ≤ 402*δ+50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L :=
      norm_actualFeatureRetainedInsertionError_le_of_mp_h2 (by omega : d ≠ 0)
        v hγ hγ1 hG hH2 L hApprox hδ1
    _ ≤ 402*δ+1/(d : ℝ)^10 := add_le_add (le_refl _) hcubicL
    _=805/(d : ℝ)^10 := by dsimp only [δ];ring

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `marked_scalar_absorption` -/

section

/-! # Dimension payment for the fully resummed marked scalar envelope

Only fixed powers of the detector degree occur here. A logarithmic degree
makes their ratio to dimension eventually small; the positive-defect
geometric sum and the final inverse-square detector cost are explicit.
No actual marked-family identity is assumed or asserted by this scalar
calculation.
-/

open Filter Topology Asymptotics
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem eventually_log_degree_polynomial_ratio_le_half (K B : ℝ) (P : ℕ) (hB : 0 ≤ B) :
    ∀ᶠd : ℕ in atTop,∀n : ℕ,(n : ℝ) ≤ K*Real.log (d : ℝ) →
      (B*((n : ℝ)+1))^P/(d : ℝ) ≤ 1/2 := by
  let C:=B*(max 0 K+1)
  have hs:=(((Real.isLittleO_pow_log_id_atTop (n:=P)).const_mul_left (2*C^P)).comp_tendsto
    tendsto_natCast_atTop_atTop).eventuallyLE
  have hl : ∀ᶠd : ℕ in atTop,1 ≤ Real.log (d : ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hs,hl,eventually_gt_atTop (0 : ℕ)] with d hs hl hd n hn
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d : ℝ):=by linarith
  have hdom : 2*C^P*Real.log (d : ℝ)^P ≤ (d : ℝ):=by
    exact (le_abs_self _).trans
      (by simpa only [Function.comp_def,id_eq,Real.norm_eq_abs,abs_of_nonneg hdR.le] using hs)
  have hbase : B*((n : ℝ)+1) ≤ C*Real.log (d : ℝ):=by
    have hK:=mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) K) hlog
    have hh : (n : ℝ)+1 ≤ (max 0 K+1)*Real.log (d : ℝ):=by nlinarith only [hn,hl,hK]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left hh hB
  have hpow:=pow_le_pow_left₀ (mul_nonneg hB (by positivity)) hbase P
  simp only [mul_pow] at hpow
  apply (div_le_iff₀ hdR).mpr
  rw [mul_pow]
  nlinarith only [hpow,hdom]

 theorem finite_positive_defect_geometric_mass_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1/2)
    (D : ℕ) :
    (∑δ∈Finset.range D,if δ=0 then (0 : ℝ) else r^δ) ≤ 1 := by
  cases D with
  | zero => simp
  | succ D =>
    rw [Finset.sum_range_succ']
    simp only [ite_true,add_zero,show ∀j : ℕ,j+1≠0 by omega,ite_false,pow_succ]
    rw [←Finset.sum_mul]
    have hlt : r < 1:=by linarith
    have hs:=MPForcedRecurrence.finite_geometric_mass_le hr0 hlt (Finset.range D)
    calc
      _≤(1-r)⁻¹*r:=mul_le_mul_of_nonneg_right hs hr0
      _≤1:=by
        rw [inv_mul_eq_div]
        exact (div_le_one (by linarith : 0 < 1-r)).mpr (by linarith)

 theorem gramMarkedDetector_scalar_polynomial_ratio_le {d n : ℕ}
    (hd : 40000 ≤ d) (hn : n ≤ d) (hlarge : 5005*Real.log (d : ℝ) ≤ n) :
    2048*(n : ℝ)^5*(d : ℝ)^2/(1001/1000 : ℝ)^(2*n) ≤ 1/(16*(d : ℝ)^2) := by
  have hdR : (40000 : ℝ) ≤ d:=by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d:=by linarith
  have hnd : (n : ℝ) ≤ d:=by exact_mod_cast hn
  have hn5:=pow_le_pow_left₀ (Nat.cast_nonneg n) hnd 5
  have hden:=gramPureDetector_log_gain (by omega : 1 ≤ d) hlarge
  have hnum : 2048*(n : ℝ)^5*(d : ℝ)^2 ≤ 2048*(d : ℝ)^7:=by
    have hh : 2048*(n : ℝ)^5 ≤ 2048*(d : ℝ)^5:=
      mul_le_mul_of_nonneg_left hn5 (by norm_num)
    have h:=mul_le_mul_of_nonneg_right hh (pow_nonneg hd0.le 2)
    convert h using 1
    ring
  calc
    _≤2048*(d : ℝ)^7/(d : ℝ)^10:=
      div_le_div₀ (by positivity) hnum (pow_pos hd0 _) hden
    _≤_:=by
      apply (div_le_div_iff₀ (pow_pos hd0 _) (by positivity : (0 : ℝ) < 16*(d : ℝ)^2)).mpr
      have h:=mul_le_mul_of_nonneg_right (by linarith : (32768 : ℝ) ≤ d)
        (pow_nonneg hd0.le 9)
      nlinarith only [h,show (d : ℝ)*(d : ℝ)^9=(d : ℝ)^10 by ring]

end EllipsoidFitting.Graph.CompressedLiftGram

end
