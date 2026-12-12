import graph.semicircle.bias
import graph.polynomial.matrix_norm_moments
import graph.norm.fixed_word

/-! # Coarse actual Chebyshev moments for the large-noise regime -/

open Filter MeasureTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion CorePhysical

/-- Absolute values are used only in the large-noise regime. -/
theorem norm_varianceChebyshev_one_coarse {d : ℕ} (Q : Mat d) (j : ℕ) :
    ‖aeval Q (varianceChebyshev 1 j)‖ ≤ (2 : ℝ)^j*(max 1 ‖Q‖)^j := by
  let M : ℝ := max 1 ‖Q‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hQ : ‖Q‖ ≤ M := le_max_right _ _
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j,ih with
    | 0,_ =>
      simp only [varianceChebyshev_zero,map_one,pow_zero,one_mul]
      by_cases hd : d = 0
      · subst d
        have hz : (1 : Mat 0) = 0 := Subsingleton.elim _ _
        rw [hz,norm_zero]
        norm_num
      · let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
        exact (norm_one : ‖(1 : Mat d)‖ = 1).le
    | 1,_ =>
      simp only [varianceChebyshev_one,aeval_X,pow_one]
      change ‖Q‖ ≤ 2*M
      linarith
    | n+2,ih =>
      have h1 := ih (n+1) (by omega)
      have h0 := ih n (by omega)
      change ‖aeval Q (varianceChebyshev 1 (n+1))‖ ≤ (2 : ℝ)^(n+1)*M^(n+1) at h1
      change ‖aeval Q (varianceChebyshev 1 n)‖ ≤ (2 : ℝ)^n*M^n at h0
      simp only [varianceChebyshev_add_two,map_sub,map_mul,aeval_X,map_one,one_mul]
      change _ ≤ (2 : ℝ)^(n+2)*M^(n+2)
      calc
        _ ≤ ‖Q*aeval Q (varianceChebyshev 1 (n+1))‖+‖aeval Q (varianceChebyshev 1 n)‖ :=
          norm_sub_le _ _
        _ ≤ ‖Q‖*‖aeval Q (varianceChebyshev 1 (n+1))‖+‖aeval Q (varianceChebyshev 1 n)‖ :=
          add_le_add_left (norm_mul_le _ _) _
        _ ≤ M*((2 : ℝ)^(n+1)*M^(n+1))+(2 : ℝ)^n*M^n :=
          add_le_add (mul_le_mul hQ h1 (norm_nonneg _) hM0) h0
        _ ≤ M*((2 : ℝ)^(n+1)*M^(n+1))+(2 : ℝ)^n*M^(n+2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hM (by omega : n ≤ n+2))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)) _
        _ ≤ _ := by
          have hprod := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
            (pow_nonneg hM0 (n+2))
          simp only [pow_succ] at hprod ⊢
          nlinarith only [hprod]

/-- An actual higher trace suffices for the coarse Chebyshev norm moment. -/
theorem integral_chebyshev_norm_even_le_coarse_radius {d m q j : ℕ}
    (f : DerivationTree →₀ ℝ) {L : ℝ} (hL : 0 ≤ L) (hq : 0 < q) (hj : 0 < j)
    (htrace : (∫ v, (evaluate v f^(j*(2*q))).trace ∂gaussianSample d m) ≤
      (d : ℝ)*(4*L)^(j*(2*q))) :
    (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*q) ∂gaussianSample d m) ≤
      ((d : ℝ)+1)*((2 : ℝ)^j*max 1 ((4*L)^j))^(2*q) := by
  have hpoint (v : Fin m → Fin d → ℝ) :
      ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*q) ≤
      (2 : ℝ)^(j*(2*q))*(1+(evaluate v f^(j*(2*q))).trace) := by
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      (norm_varianceChebyshev_one_coarse (evaluate v f) j) (2*q)
    rw [mul_pow,← pow_mul,← pow_mul] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hs : ‖evaluate v f‖ ≤ 1
    · rw [max_eq_left hs,one_pow]
      apply le_add_of_nonneg_right
      simpa only [show 2*(j*q)=j*(2*q) by ring] using
        trace_pow_two_mul_nonneg (evaluate_isSymm f v) (j*q)
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hs))]
      have hn := norm_even_le_symmetric_trace (evaluate_isSymm f v) (Nat.mul_pos hj hq)
      rw [show 2*(j*q)=j*(2*q) by ring] at hn
      exact hn.trans (le_add_of_nonneg_left (by norm_num))
  have hint : Integrable (fun v : Fin m → Fin d → ℝ =>
      (evaluate v f^(j*(2*q))).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow (evaluate_isPolyFn f) _).integrable
  have hb : (∫ v, ‖aeval (evaluate v f) (varianceChebyshev 1 j)‖^(2*q) ∂gaussianSample d m) ≤
      (2 : ℝ)^(j*(2*q))*(1+(d : ℝ)*(4*L)^(j*(2*q))) := by
    calc
      _ ≤ ∫ v, (2 : ℝ)^(j*(2*q))*(1+(evaluate v f^(j*(2*q))).trace)
          ∂gaussianSample d m :=
        integral_mono_of_nonneg (Eventually.of_forall (fun v => pow_nonneg (norm_nonneg _) _))
          (((integrable_const 1).add hint).const_mul _) (Eventually.of_forall hpoint)
      _ = (2 : ℝ)^(j*(2*q))*(1+∫ v, (evaluate v f^(j*(2*q))).trace ∂gaussianSample d m) := by
        rw [integral_const_mul,integral_add (integrable_const 1) hint]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right htrace 1) (by positivity)
  let B : ℝ := max 1 ((4*L)^j)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hpow : (4*L)^(j*(2*q)) ≤ B^(2*q) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by positivity) _) (le_max_right _ _) _
  have hnum : 1+(d : ℝ)*(4*L)^(j*(2*q)) ≤ ((d : ℝ)+1)*B^(2*q) := by
    have hh : (1 : ℝ) ≤ B^(2*q) := one_le_pow₀ hB
    have hm := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)
    nlinarith
  apply hb.trans
  calc
    _ ≤ (2 : ℝ)^(j*(2*q))*(((d : ℝ)+1)*B^(2*q)) :=
      mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = _ := by rw [mul_pow,pow_mul]; ring

/-- The fixed proper-word count supplies the preceding higher trace for
signed coefficients after exact isomorphism collection. -/
theorem integral_evaluate_trace_even_le_coarse {d m q j D : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d) (hq : 0 < q) (hj : 0 < j)
    (hproper : ∀ t ∈ f.support, Cactus.Proper t)
    (hcost : ∀ t ∈ f.support, t.cost ≤ D)
    {γ : ℝ} (hcal : (m : ℝ)/(d : ℝ)^2=γ/2) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsmall : (fixedWordCoreBase ((j*(2*q))*D) : ℝ)/d ≤ 1/2) :
    ∃ g : DerivationTree →₀ ℝ, NonnegativeMoments.Separated g ∧
      g.support ⊆ f.support ∧ finiteCoefficientL1 g ≤ finiteCoefficientL1 f ∧
      (∀ x, leadingVariance x g=leadingVariance x f) ∧
      (∫ v, (evaluate v f^(j*(2*q))).trace ∂gaussianSample d m) ≤
        (d : ℝ)*(4*finiteCoefficientL1 g)^(j*(2*q)) := by
  obtain ⟨g,hsub,hL,hsep,hpos,hvar,htrace⟩ := NonnegativeMoments.exists_nonnegative_separated_majorant f
  refine ⟨g,hsep,hsub,hL,hvar,?_⟩
  apply (le_abs_self _).trans ((htrace d m _).trans ?_)
  exact integral_nonnegative_evaluate_trace_pow_le_fixed_words g hd (Nat.mul_pos hj (by omega))
    hpos (fun t ht => hproper t (hsub ht)) (fun t ht => hcost t (hsub ht)) hcal hγ hγ1 hsmall

end EllipsoidFitting.Graph.OriginalEstimatesProof
