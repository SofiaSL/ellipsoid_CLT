import graph.vertical.initial.joint.prefix_alignment
import graph.mp.inverse_insertion
import graph.offdiag.lift

/-!
# Terminal

This module collects the following parts, each in its own section:

- `terminal_spectral`
- `terminal_transfer`
-/

/-! ## `terminal_spectral` -/

section

open Matrix Polynomial Filter
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion CompressedLiftGram HorizontalMPEvolution VerticalLongFiniteCoefficients
  MPForcedRecurrence MPInverse WrapTelescope MPInsertion
variable {d m : ℕ}

/-- The actual derivative initial lies in the lift range, so its
terminal response has no component in the zero eigenspace. -/
noncomputable def sourceDerivativeInitialCoordinates (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) : Fin m→ℝ :=
  -(∑τ∈H.support,H τ • sourceDerivativeWeight τ v)

theorem sourceDerivativeInitial_eq_offdiagLift (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) :
    sourceDerivativeInitial H v=offdiagLift v (sourceDerivativeInitialCoordinates H v) :=by
  simp only [sourceDerivativeInitial,FreshBoundaryCovariance.boundaryInitialOf,
    sourceDerivativeInitialCoordinates,map_neg,map_sum,map_smul]

theorem sourceDerivativeInitial_terminal_intertwine (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) (γ : ℝ) (L : ℕ) :
    aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
        (sourceDerivativeInitial H v)=
      offdiagLift v ((aeval (offdiagGram v) (rawMPPrimitivePolynomial γ (L+2)))*ᵥ
        sourceDerivativeInitialCoordinates H v) :=by
  rw [sourceDerivativeInitial_eq_offdiagLift,offdiagLift_matrix_polynomial_intertwine]

/-- The actual padded raw primitive decays on the positive Gram band.
The zero spectral branch is excluded explicitly by this MP hypothesis. -/
theorem norm_rawMPPrimitive_add_two_le_of_mp_window {G : Mat m} {γ : ℝ}
    (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (G-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(1001/1000 : ℝ)))
    (L : ℕ) :
    ‖aeval G (rawMPPrimitivePolynomial γ (L+2))‖≤
      64*(L+3 : ℝ)*(15/16 : ℝ)^L :=by
  let B : ℝ :=(L+3 : ℝ)*(15/16 : ℝ)^L
  have hB : 0≤ B :=by positivity
  have hs (n : ℕ) : ‖aeval G (signedOrthogonalMode γ n)‖≤
      (n+1 : ℝ)*(15/16 : ℝ)^n :=by
    simpa only [signedOrthogonalMode,map_smul,norm_smul,Real.norm_eq_abs,abs_pow,
      abs_neg,abs_one,one_pow,one_mul,Nat.cast_add,Nat.cast_one] using
      norm_aeval_mpOrthogonal_le_of_mp_window hγ hγ1 hG n
  have hm (j : ℕ) (hj : j≤2) : ‖aeval G (signedOrthogonalMode γ (L+j))‖≤ B :=by
    apply (hs (L+j)).trans
    rw [pow_add]
    push_cast
    have ht : (15/16 : ℝ)^j≤1 :=pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [B]
    have hn : (L+j+1 : ℝ)≤ L+3 :=by exact_mod_cast (show L+j+1≤ L+3 by omega)
    calc
      _≤(L+3 : ℝ)*((15/16 : ℝ)^L*1) :=
        mul_le_mul hn (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)
      _=_ :=by rw [mul_one]
  have hc : ‖1/(1-γ)^2‖≤(16 : ℝ) :=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<1-γ))).mpr
    nlinarith [sq_nonneg (γ-3/4)]
  have h2 : ‖2*γ‖≤(2 : ℝ) :=by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hsq : ‖γ^2‖≤(1 : ℝ) :=by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [rawMPPrimitivePolynomial_add_two_eq_second_difference γ (by linarith : γ≠1),map_smul,norm_smul]
  apply (mul_le_mul hc (le_refl _) (norm_nonneg _) (by norm_num : (0 : ℝ)≤16)).trans
  have hi : ‖aeval G (signedOrthogonalMode γ (L+2)-(2*γ) •
      signedOrthogonalMode γ (L+1)+γ^2 • signedOrthogonalMode γ L)‖≤4*B :=by
    simp only [map_add,map_sub,map_smul]
    have hfirst :=norm_sub_le (aeval G (signedOrthogonalMode γ (L+2)))
      ((2*γ) • aeval G (signedOrthogonalMode γ (L+1)))
    have hh :=(norm_add_le
      (aeval G (signedOrthogonalMode γ (L+2))-(2*γ) • aeval G (signedOrthogonalMode γ (L+1)))
      (γ^2 • aeval G (signedOrthogonalMode γ L))).trans
      (add_le_add hfirst (le_refl _))
    simp only [norm_smul] at hh
    have hm0 : ‖aeval G (signedOrthogonalMode γ L)‖≤ B :=by simpa only [Nat.add_zero] using hm 0 (by omega)
    have hm1 :=hm 1 (by omega)
    have hm2 :=hm 2 (by omega)
    have ht1 :=mul_le_mul h2 hm1 (norm_nonneg _) (by norm_num : (0 : ℝ)≤2)
    have ht2 :=mul_le_mul hsq hm0 (norm_nonneg _) (by norm_num : (0 : ℝ)≤1)
    nlinarith
  convert mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ)≤16) using 1
  dsimp only [B]
  ring

theorem sourceDerivativeInitial_terminal_frob_le (H : FramedCombination)
    (v : Fin m→ Fin d→ℝ) {γ : ℝ} (hγ : 1/4≤γ) (hγ1 : γ≤3/4)
    (hG : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(1001/1000 : ℝ))) (L : ℕ) :
    let E :=aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (L+2))
      (sourceDerivativeInitial H v)
    frobInner E E≤4*(64*(L+3 : ℝ)*(15/16 : ℝ)^L)^2*
      (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v) :=by
  dsimp only
  rw [sourceDerivativeInitial_terminal_intertwine]
  apply (offdiagLift_mulVec_frob_le_of_mp_window v hγ hγ1 hG _ _).trans
  apply mul_le_mul_of_nonneg_right _ (by simpa using
    (dotProduct_star_self_nonneg (sourceDerivativeInitialCoordinates H v)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_rawMPPrimitive_add_two_le_of_mp_window hγ hγ1 hG L) 2)
    (by norm_num)

/-- At the actual long cutoff, the terminal derivative response gains
d^-20 in energy using only the literal MP gate. -/
theorem eventually_sourceDerivativeInitial_terminal_frob_le
    (κ : ℝ) (hκ : 1280≤κ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m N : ℕ) (H : FramedCombination) (v : Fin m→ Fin d→ℝ)
      (γ : ℝ), 1/4≤γ → γ≤3/4 →
      QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) →
      let E :=aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ (mpLongInverseCap κ d N))
        (sourceDerivativeInitial H v)
      frobInner E E≤4*((d : ℝ)^(-10 : ℝ))^2*
        (sourceDerivativeInitialCoordinates H v ⬝ᵥ sourceDerivativeInitialCoordinates H v) :=by
  filter_upwards [eventually_mpInsertion_cubic_tail_sub_two_le κ hκ,
    Quantitative.tendsto_log_dimension.eventually_ge_atTop (1 : ℝ)]
    with d hdecay hlog m N H v γ hγ hγ1 hG
  let T :=mpLongInverseCap κ d N
  let L :=T-2
  have hTceil : κ*Real.log (d : ℝ)≤(T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N (Nat.ceil (κ*Real.log (d : ℝ)))))
  have hTreal : (2 : ℝ)≤ T :=by nlinarith only [hTceil,hlog,hκ]
  have hT : 2≤ T :=by exact_mod_cast hTreal
  have hLT : L+2=T :=Nat.sub_add_cancel hT
  have hc : 64*(L+3 : ℝ)≤50000*(L+2 : ℝ)^3 :=by
    nlinarith [Nat.cast_nonneg (α:=ℝ) L,sq_nonneg (L : ℝ)]
  have hB : 64*(L+3 : ℝ)*(15/16 : ℝ)^L≤(d : ℝ)^(-10 : ℝ) :=by
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    simpa only [L,T,Nat.cast_add,Nat.cast_ofNat] using hdecay N
  dsimp only
  rw [show mpLongInverseCap κ d N=L+2 from hLT.symm]
  apply (sourceDerivativeInitial_terminal_frob_le H v hγ hγ1 hG L).trans
  apply mul_le_mul_of_nonneg_right _ (by simpa using
    (dotProduct_star_self_nonneg (sourceDerivativeInitialCoordinates H v)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 2) (by norm_num)

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end

/-! ## `terminal_transfer` -/

section

open Matrix Polynomial
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalLongNormalOccupied
open ProperRecursion OriginalEstimatesProof CompressedLiftGram HorizontalMPEvolution
  VerticalLongFiniteCoefficients MPInverse MPForcedRecurrence WrapTelescope
variable {d m : ℕ}

noncomputable def initialDerivativeTerminal (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) : Mat d :=
  aeval (offdiagLiftConstraint v) (rawMPPrimitivePolynomial γ T) (sourceDerivativeInitial H v)

theorem initialDerivativeTerminal_isSymm (H : FramedCombination)
    (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    (initialDerivativeTerminal H v γ T).IsSymm := by
  rw [initialDerivativeTerminal,sourceDerivativeInitial_eq_offdiagLift,
    offdiagLift_matrix_polynomial_intertwine]
  exact offdiagLift_isSymm v _

theorem initialDerivativeTerminal_zero (v : Fin m → Fin d → ℝ) (γ : ℝ) (T : ℕ) :
    initialDerivativeTerminal 0 v γ T=0 := by
  have hz : sourceDerivativeInitial (0 : FramedCombination) v=0 := by
    simp only [sourceDerivativeInitial,FreshBoundaryCovariance.boundaryInitialOf,
      Finsupp.support_zero,Finset.sum_empty,neg_zero]
  rw [initialDerivativeTerminal,hz,map_zero]

theorem terminal_energy_le_coarse_radius {x F e : ℝ} (hx : 4≤ x)
    (he : e≤ F^2*x^8) :
    4*(x^(-10 : ℝ))^2*e≤(F*x^(-3/8 : ℝ))^2 := by
  have hx0 : 0< x := by linarith only [hx]
  have hx1 : 1≤ x := by linarith only [hx]
  have hp : 4*x^(-12 : ℝ)≤ x^(-3/4 : ℝ) := by
    calc
      _ ≤ x*x^(-12 : ℝ) := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
      _ = x^(-11 : ℝ) := by
        calc
          x*x^(-12 : ℝ)=x^(1 : ℝ)*x^(-12 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hx0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  calc
    _ ≤ 4*(x^(-10 : ℝ))^2*(F^2*x^8) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 4*F^2*x^(-12 : ℝ) := by
      rw [←Real.rpow_mul_natCast hx0.le]
      rw [←Real.rpow_natCast x 8]
      calc
        _ = 4*F^2*(x^((-10 : ℝ)*2)*x^(8 : ℝ)) := by ring!
        _ = _ := by rw [←Real.rpow_add hx0]; norm_num
    _ ≤ F^2*x^(-3/4 : ℝ) := by
      convert mul_le_mul_of_nonneg_left hp (sq_nonneg F) using 1
      ring
    _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hx0.le]; norm_num

end EllipsoidFitting.Graph.VerticalLongNormalOccupied

end
