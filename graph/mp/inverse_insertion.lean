import graph.mp.gram_primal_inverse_eventual
import graph.mp.inverse
import graph.offdiag.schur.projected_deficit_decomposition
import graph.mp.long_cap_label_room

/-!
# Inverse insertion

This module collects the following parts, each in its own section:

- `inverse_insertion_window_bound`: Norm bounds for the genuine NONCOMMUTING inverse insertion. All estimates use the actual MP window. The direction remains between its two polynomial factors. The final direction is literally Ctf*Ctfᵀ;
- `inverse_insertion_long_cap`: Uniform inverse-insertion accuracy at the LITERAL true cap minus2. The cubic prefactor is absorbed before the logarithmic exponential bound. No upper bound on N, no extra probability event and no coll
-/

/-! ## `inverse_insertion_window_bound` -/

section

/-! Norm bounds for the genuine NONCOMMUTING inverse insertion.
All estimates use the actual MP window. The direction remains between
its two polynomial factors. The final direction is literally Ctf*Ctfᵀ;
no collision-family identification or source-energy estimate is asserted. -/
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse CompressedLiftGram
variable {m d : ℕ}

/-- The actual MP operator modes, with their original aspect and window. -/
theorem norm_aeval_mpOrthogonal_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (n : ℕ) :
    ‖aeval G (mpOrthogonal γ n)‖ ≤ ((n+1 : ℕ) : ℝ)*(15/16 : ℝ)^n := by
  have hself : IsSelfAdjoint G :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_of_shifted_qfBound hG)).isSelfAdjoint
  rw [←cfc_polynomial (mpOrthogonal γ n) G hself]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hw := spectrum_abs_sub_le_of_shifted_qfBound hG hx
  have hρ := mp_window_geometric_ratio hγ1
  have ho := mpOrthogonal_eval_bound (by linarith : 0<γ)
    (by norm_num : (1 : ℝ) ≤ 1001/1000) hw n
  have hb : |(mpOrthogonal γ n).eval x| ≤ ((n+1 : ℕ) : ℝ)*(15/16 : ℝ)^n :=
    ho.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1 hρ.2 n)
      (Nat.cast_nonneg (n+1)))
  simpa only [Real.norm_eq_abs] using hb

/-- Bound each actual ordered term, then sum its TRUE n+1 positions.
No independent rectangle or commuting-direction rule is used. -/
theorem norm_orthogonalInsertionConvolution_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (n : ℕ) :
    ‖orthogonalInsertionConvolution γ G M n‖ ≤ 
      ‖M‖*((n+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^n := by
  have ht (r : ℕ) (hr : r∈Finset.range (n+1)) :
      ‖aeval G (mpOrthogonal γ r)*M*aeval G (mpOrthogonal γ (n-r))‖ ≤ 
        ‖M‖*((n+1 : ℕ) : ℝ)^2*(15/16 : ℝ)^n := by
    have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hleft := norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG r
    have hright := norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG (n-r)
    have hpow : (15/16 : ℝ)^r*(15/16 : ℝ)^(n-r)=(15/16 : ℝ)^n := by
      rw [←pow_add,Nat.add_sub_of_le hrn]
    have hc : ((r+1 : ℕ) : ℝ)*((n-r+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ)^2 := by
      have h1 : ((r+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r+1 ≤ n+1)
      have h2 : ((n-r+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n-r+1 ≤ n+1)
      calc
        _ ≤ ((n+1 : ℕ) : ℝ)*((n+1 : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _=_ := by ring
    calc
      _ ≤ (‖aeval G (mpOrthogonal γ r)‖*‖M‖)*‖aeval G (mpOrthogonal γ (n-r))‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ((((r+1 : ℕ) : ℝ)*(15/16 : ℝ)^r)*‖M‖)*
          (((n-r+1 : ℕ) : ℝ)*(15/16 : ℝ)^(n-r)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hleft (norm_nonneg _)) hright
          (norm_nonneg _) (by positivity)
      _=‖M‖*(((r+1 : ℕ) : ℝ)*((n-r+1 : ℕ) : ℝ))*
          ((15/16 : ℝ)^r*(15/16 : ℝ)^(n-r)) := by ring
      _=‖M‖*(((r+1 : ℕ) : ℝ)*((n-r+1 : ℕ) : ℝ))*(15/16 : ℝ)^n := by rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (by positivity)
  unfold orthogonalInsertionConvolution
  calc
    _ ≤ ∑r∈Finset.range (n+1),‖aeval G (mpOrthogonal γ r)*M*aeval G (mpOrthogonal γ (n-r))‖ :=
      norm_sum_le _ _
    _ ≤ ∑_r∈Finset.range (n+1),‖M‖*((n+1 : ℕ) : ℝ)^2*(15/16 : ℝ)^n :=
      Finset.sum_le_sum ht
    _=_ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem norm_matrixInsertion_mpOrthogonal_succ_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (n : ℕ) :
    ‖matrixInsertion G (mpOrthogonal γ (n+1)) M‖ ≤ 
      ‖M‖*((n+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^n := by
  rw [matrixInsertion_mpOrthogonal_convolution]
  exact norm_orthogonalInsertionConvolution_le M hγ hγ1 hG n

/-- The two boundary modes share their ORIGINAL sign and the SAME direction. -/
noncomputable def inverseInsertionBoundary (γ : ℝ) (G M : Mat m) (L : ℕ) : Mat m :=
  (-1 : ℝ)^L • (matrixInsertion G (mpOrthogonal γ (L+1)) M+
    γ • matrixInsertion G (mpOrthogonal γ L) M)

@[simp] theorem inverseInsertionBoundary_zero (γ : ℝ) (G M : Mat m) :
    inverseInsertionBoundary γ G M 0=M := by
  simp only [inverseInsertionBoundary,pow_zero,one_smul,Nat.zero_add,
    mpOrthogonal_zero,matrixInsertion_one,LinearMap.zero_apply,smul_zero,add_zero]
  simpa only [Nat.zero_add,orthogonalInsertionConvolution_zero] using
    matrixInsertion_mpOrthogonal_convolution γ G M 0

/-- Gamma<=rho lets the lower boundary mode retain the SAME rho^L rate. -/
theorem norm_inverseInsertionBoundary_le {G : Mat m} (M : Mat m) {γ : ℝ}
    (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    ‖inverseInsertionBoundary γ G M L‖ ≤ 
      2*‖M‖*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
  cases L with
  | zero =>
      rw [inverseInsertionBoundary_zero]
      norm_num only [Nat.zero_add,Nat.cast_one,one_pow,pow_zero,mul_one]
      nlinarith [norm_nonneg M]
  | succ k =>
      have hγ0 : 0 ≤ γ := by linarith
      have hγρ : γ ≤ (15/16 : ℝ) := by linarith
      have hp : ((k+1 : ℕ) : ℝ)^3 ≤ ((k+2 : ℕ) : ℝ)^3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k+1 ≤ k+2)) 3
      have hs : γ*(‖M‖*((k+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^k) ≤ 
          (15/16 : ℝ)*(‖M‖*((k+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^k) :=
        mul_le_mul hγρ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by positivity))
          (by positivity) (by norm_num)
      calc
        _ ≤ ‖matrixInsertion G (mpOrthogonal γ (k+2)) M‖+
            γ*‖matrixInsertion G (mpOrthogonal γ (k+1)) M‖ := by
          simp only [inverseInsertionBoundary,norm_smul,Real.norm_eq_abs,abs_pow,
            abs_neg,abs_one,one_pow,one_mul]
          exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hγ0])
        _ ≤ ‖M‖*((k+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^(k+1)+
            γ*(‖M‖*((k+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^k) :=
          add_le_add (norm_matrixInsertion_mpOrthogonal_succ_le M hγ hγ1 hG (k+1))
            (mul_le_mul_of_nonneg_left (norm_matrixInsertion_mpOrthogonal_succ_le M hγ hγ1 hG k) hγ0)
        _ ≤ ‖M‖*((k+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^(k+1)+
            (15/16 : ℝ)*(‖M‖*((k+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^k) := add_le_add (le_refl _) hs
        _=_ := by rw [pow_succ]; ring

/-- Literal actual feature direction, not a supplied matrix/norm oracle. -/
noncomputable def actualFeatureInsertionRemainder (v : Fin m → Fin d → ℝ)
    (γ : ℝ) (L : ℕ) : Mat m :=
  matrixInsertion (offdiagGram v) (mpInversePolynomial γ L)
      (traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)+
    (offdiagGram v)⁻¹*(traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ)*
      (offdiagGram v)⁻¹

/-- Actual MP/H2 gates bound the true inverse-insertion remainder.
The constant mode L=0 and empty sample matrix remain included. -/
theorem norm_actualFeatureInsertionRemainder_le_of_mp_h2 (hd : d ≠ 0)
    (v : Fin m → Fin d → ℝ) {γ : ℝ} (hγ : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (hH2 : ‖(centeredSquareCoordinates v)ᵀ*centeredSquareCoordinates v‖ ≤ 2) (L : ℕ) :
    ‖actualFeatureInsertionRemainder v γ L‖ ≤ 50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
  let G := offdiagGram v
  let M := traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ
  let E := inverseInsertionBoundary γ G M L
  have hM : ‖M‖ ≤ 2 := by
    change ‖traceFreeDiagonalCoordinates v*(traceFreeDiagonalCoordinates v)ᵀ‖ ≤ 2
    rw [←traceFreeDiagonalFeatureGram_eq_coordinates_mul_transpose]
    exact (norm_traceFreeDiagonalFeatureGram_le_centeredSquareGram hd v).trans hH2
  have hB : ‖G⁻¹‖ ≤ 100 := norm_inverse_le_of_mp_window hγ hγ1 hG
  have hApprox : ‖G⁻¹-aeval G (mpInversePolynomial γ L)‖ ≤ 
      200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L := by
    calc
      _=‖aeval G (mpInversePolynomial γ L)-G⁻¹‖ := norm_sub_rev _ _
      _ ≤ _ := (mpInversePolynomial_matrix_error hγ hγ1 hG L).2
  have hE : ‖E‖ ≤ 4*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
    calc
      _ ≤ 2*‖M‖*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L :=
        norm_inverseInsertionBoundary_le M hγ hγ1 hG L
      _ ≤ 2*2*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity : (0 : ℝ) ≤ ((L+1 : ℕ) : ℝ)^3)) (by positivity)
      _=_ := by ring
  have hinner : ‖M*(G⁻¹-aeval G (mpInversePolynomial γ L))+E‖ ≤ 
      2*(200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)+
        4*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
    exact (norm_add_le _ _).trans (add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hM hApprox (norm_nonneg _) (by norm_num))) hE)
  have hlarge : ((L+2 : ℕ) : ℝ) ≤ ((L+2 : ℕ) : ℝ)^3 := by
    have hx : (1 : ℝ) ≤ ((L+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L+2)
    have hx2 : (1 : ℝ) ≤ ((L+2 : ℕ) : ℝ)^2 := one_le_pow₀ hx
    have hh := mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg (L+2) : (0 : ℝ) ≤ ((L+2 : ℕ) : ℝ))
    calc
      _ ≤ ((L+2 : ℕ) : ℝ)*((L+2 : ℕ) : ℝ)^2 := by simpa only [mul_one] using hh
      _=_ := by ring
  have hsmall : ((L+1 : ℕ) : ℝ)^3 ≤ ((L+2 : ℕ) : ℝ)^3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : L+1 ≤ L+2)) 3
  change ‖matrixInsertion G (mpInversePolynomial γ L) M+G⁻¹*M*G⁻¹‖ ≤ _
  rw [matrixInsertion_mpInverse_plus_inverse_sandwich γ G M (isUnit_det_of_mp_window hγ hγ1 hG) L]
  change ‖G⁻¹*(M*(G⁻¹-aeval G (mpInversePolynomial γ L))+E)‖ ≤ _
  calc
    _ ≤ ‖G⁻¹‖*‖M*(G⁻¹-aeval G (mpInversePolynomial γ L))+E‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 100*(2*(200*((L+2 : ℕ) : ℝ)*(15/16 : ℝ)^L)+
        4*((L+1 : ℕ) : ℝ)^3*(15/16 : ℝ)^L) :=
      mul_le_mul hB hinner (norm_nonneg _) (by norm_num)
    _=(40000*((L+2 : ℕ) : ℝ)+400*((L+1 : ℕ) : ℝ)^3)*(15/16 : ℝ)^L := by ring
    _ ≤ 50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [pow_nonneg (Nat.cast_nonneg (L+2) : (0 : ℝ) ≤ ((L+2 : ℕ) : ℝ)) 3]

end EllipsoidFitting.Graph.MPInsertion

end

/-! ## `inverse_insertion_long_cap` -/

section

/-! Uniform inverse-insertion accuracy at the LITERAL true cap minus2.
The cubic prefactor is absorbed before the logarithmic exponential bound.
No upper bound on N, no extra probability event and no collision/source
family identification is used. -/
open Filter Topology Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.MPInsertion
open MPInverse Quantitative

/-- A cubic boundary factor is still dimension-small at the true padded
cap, uniformly over ALL N. In particular no baseline cutoff factor occurs. -/
theorem eventually_mpInsertion_cubic_tail_sub_two_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ N : ℕ,
      50000*((mpLongInverseCap κ d N-2+2 : ℕ) : ℝ)^3*
        (15/16 : ℝ)^(mpLongInverseCap κ d N-2) ≤ (d : ℝ)^(-10 : ℝ) := by
  let s : ℝ := Real.sqrt (15/16 : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs63 : s ≤ 63/64 := by
    dsimp only [s]
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  have hs1 : s < 1 := by linarith
  have hs2 : s^2=(15/16 : ℝ) := Real.sq_sqrt (by norm_num)
  have hlogs : Real.log s ≤ -1/64 := by
    have h := Real.log_le_sub_one_of_pos hs0
    linarith
  have ht0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 hs0.le hs1
  have ht1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hs0.le hs1
  have ht2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hs0.le hs1
  have ht3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 hs0.le hs1
  have ht : Tendsto (fun L : ℕ=>50000*((L+2 : ℕ) : ℝ)^3*s^L) atTop (𝓝 0) := by
    convert ((ht3.add (ht2.const_mul 6)).add
      ((ht1.const_mul 12).add (ht0.const_mul 8))).const_mul 50000 using 1
    · funext L
      push_cast
      ring
    · norm_num
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp
    (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  filter_upwards [tendsto_log_dimension.eventually_ge_atTop (((L0 : ℝ)+2)/1280),
    tendsto_log_dimension.eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (1 : ℕ)]
    with d hlogL0 hlog1 hd N
  let T := mpLongInverseCap κ d N
  let L := T-2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := zero_lt_one.trans_le hdR
  have hlog0 : 0 ≤ Real.log (d : ℝ) := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hTceil : κ*Real.log (d : ℝ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hκlog : 1280*Real.log (d : ℝ) ≤ κ*Real.log (d : ℝ) :=
    mul_le_mul_of_nonneg_right hκ hlog0
  have hbig : (1280 : ℝ) ≤ κ*Real.log (d : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 1280)
    linarith
  have hT : 2 ≤ T := by
    have hh : (2 : ℝ) ≤ T := by linarith
    exact_mod_cast hh
  have hLnat : L+2=T := Nat.sub_add_cancel hT
  have hLcast : (L : ℝ)+2=(T : ℝ) := by exact_mod_cast hLnat
  have hL0R : (L0 : ℝ) ≤ L := by nlinarith
  have hL0N : L0 ≤ L := by exact_mod_cast hL0R
  have hsmall := hL0 L hL0N
  have hLhalf : (κ/2)*Real.log (d : ℝ) ≤ L := by nlinarith
  have hk : Real.log s*(κ/2) ≤ -10 := by
    have hm := mul_le_mul_of_nonneg_right hlogs (by linarith : (0 : ℝ) ≤ κ/2)
    have hn := mul_le_mul_of_nonpos_left (by linarith : (640 : ℝ) ≤ κ/2)
      (by norm_num : (-1/64 : ℝ) ≤ 0)
    nlinarith
  have hpower : s^L ≤ (d : ℝ)^(-10 : ℝ) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hs0,Real.rpow_def_of_pos hdpos]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonpos_left hLhalf (show Real.log s ≤ 0 by linarith)
    have hn := mul_le_mul_of_nonneg_right hk hlog0
    nlinarith
  change 50000*((L+2 : ℕ) : ℝ)^3*(15/16 : ℝ)^L ≤ _
  calc
    _=(50000*((L+2 : ℕ) : ℝ)^3*s^L)*s^L := by
      rw [←hs2,pow_two,mul_pow]
      ring
    _ ≤ 1*s^L := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs0.le L)
    _=s^L := one_mul _
    _ ≤ _ := hpower

/-- The SAME actual MP/H2 gates now bound the concrete Ctf*Ctfᵀ inverse
insertion error at the true T-2 cutoff. No source energy is presumed. -/
theorem eventually_actualFeatureInsertionRemainder_sub_two_le (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖(CompressedLiftGram.centeredSquareCoordinates v)ᵀ*
        CompressedLiftGram.centeredSquareCoordinates v‖ ≤ 2 →
      ‖actualFeatureInsertionRemainder v γ (mpLongInverseCap κ d N-2)‖ ≤ (d : ℝ)^(-10 : ℝ) := by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    eventually_ge_atTop (1 : ℕ)] with d hcap hd m N γ v hγ hγ1 hG hH2
  exact (norm_actualFeatureInsertionRemainder_le_of_mp_h2 (by omega : d ≠ 0)
    v hγ hγ1 hG hH2 (mpLongInverseCap κ d N-2)).trans (hcap N)

/-- A direct reciprocal-power version for deterministic matrix-error transfers. -/
theorem eventually_actualFeatureInsertionRemainder_sub_two_le_inv_dimension_tenth
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖(CompressedLiftGram.centeredSquareCoordinates v)ᵀ*
        CompressedLiftGram.centeredSquareCoordinates v‖ ≤ 2 →
      ‖actualFeatureInsertionRemainder v γ (mpLongInverseCap κ d N-2)‖ ≤ 1/(d : ℝ)^10 := by
  filter_upwards [eventually_actualFeatureInsertionRemainder_sub_two_le κ hκ] with d hd
  intro m N γ v hγ hγ1 hG hH2
  have h := hd m N γ v hγ hγ1 hG hH2
  rw [show (-10 : ℝ)=-(10 : ℝ) by norm_num,Real.rpow_neg (Nat.cast_nonneg d),Real.rpow_ofNat] at h
  simpa only [one_div] using h

/-- Actual entry errors inherit the SAME uniform true-cap bound. -/
theorem eventually_actualFeatureInsertionRemainder_sub_two_entry_le
    (κ : ℝ) (hκ : 1280 ≤ κ) :
    ∀ᶠ d : ℕ in atTop,∀ (m N : ℕ) (γ : ℝ) (v : Fin m → Fin d → ℝ),
      1/4 ≤ γ → γ ≤ 3/4 →
      QFBound (CompressedLiftGram.offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      ‖(CompressedLiftGram.centeredSquareCoordinates v)ᵀ*
        CompressedLiftGram.centeredSquareCoordinates v‖ ≤ 2 →
      ∀i j : Fin m,|actualFeatureInsertionRemainder v γ (mpLongInverseCap κ d N-2) i j| ≤ 1/(d : ℝ)^10 := by
  filter_upwards [eventually_actualFeatureInsertionRemainder_sub_two_le_inv_dimension_tenth κ hκ]
    with d hd
  intro m N γ v hγ hγ1 hG hH2 i j
  exact (VerticalInverse.abs_entry_le_l2_opNorm _ i j).trans (hd m N γ v hγ hγ1 hG hH2)

end EllipsoidFitting.Graph.MPInsertion

end
