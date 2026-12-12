import graph.offdiag.gram.actual.mp_window
import graph.offdiag.gram.window.marked_signed_reduction
import graph.offdiag.schur.random.centered_norm_moment

/-!
# Tight window

This module collects the following parts, each in its own section:

- `positive_defect_complete_signed_family`
- `tight_window`: A tighter off-diagonal Gram window
-/

/-! ## `positive_defect_complete_signed_family` -/

section

open MeasureTheory Matrix Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse

/-- Every nonempty genuine trace has at least one sample class. -/
theorem gramMinimalConfiguration_deficit_le_twice_length {k : ℕ}
    (hk : 0 < k) (A : GramMinimalConfiguration k) :
    gramDimensionDeficit A.1  ≤  (2*k : ℕ) := by
  have hS : 0 < Nat.card (Quotient A.1.sample) := by
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨Quotient.mk _ (⟨0,hk⟩ : Fin k)⟩,inferInstance⟩
  unfold gramDimensionDeficit
  omega

/-- Above the actual degree-supported maximum deficit the literal high
family is empty at every degree, before using any polynomial inequality. -/
theorem gramFiniteHighDefectPolynomialMoment_eq_zero_of_cutoff_gt_twice_degree
    (d m D : ℕ) (p : ℝ[X]) (hD : 2*p.natDegree < D) :
    gramFiniteHighDefectPolynomialMoment d m D p = 0 := by
  unfold gramFiniteHighDefectPolynomialMoment
  apply Finset.sum_eq_zero
  intro k hk
  have hkp : k  ≤  p.natDegree := by
    have hh := Finset.mem_range.mp hk
    omega
  have hz : gramFiniteHighDefectTraceMoment k d m D = 0 := by
    by_cases hk0 : k = 0
    · simp only [gramFiniteHighDefectTraceMoment,hk0,ite_true]
    · rw [gramFiniteHighDefectTraceMoment,ite_eq_right hk0]
      apply Finset.sum_eq_zero
      intro A _
      have hb := gramMinimalConfiguration_deficit_le_twice_length
        (by omega : 0 < k) A
      have hlt : gramDimensionDeficit A.1 < (D : ℤ) := by omega
      rw [ite_eq_right (not_le.mpr hlt)]
  rw [hz,mul_zero]

/-- The entire original signed positive-defect polynomial moment is the
actual pure sector plus the complete independently resummed marked family.
No selected image, coefficient absolute value, or high-defect oracle occurs. -/
theorem gramFinitePositiveDefectPolynomialMoment_eq_complete_independent
    (d m : ℕ) (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) (p : ℝ[X]) :
    gramFinitePositiveDefectPolynomialMoment d m p =
      gramActualPurePositivePolynomialMoment d m p +
        gramActualIndependentPositiveStripMoment (2*p.natDegree+3) d m γ p := by
  rw [gramFinitePositiveDefectPolynomialMoment_eq_low_add_high d m
    (show 1  ≤  2*p.natDegree+3 by omega) p,
    gramFiniteHighDefectPolynomialMoment_eq_zero_of_cutoff_gt_twice_degree
      d m (2*p.natDegree+3) p (by omega),add_zero,
    gramFiniteLowPositiveDefectPolynomialMoment_eq_pure_add_marked d m
      (2*p.natDegree+3) (by omega) p,
    gramActualMarkedLowPolynomialMoment_eq_independent
      (2*p.natDegree+3) d m hd hcal p]

/-- Literal expected random Schur center with its full signed error family. -/
theorem integral_schurRandomTraceCenter_eq_complete_signed_families
    (d m : ℕ) (hd : 1 < d) {γ : ℝ}
    (hcal : 2*((m : ℝ)/(d : ℝ)^2) = γ) (p : ℝ[X]) :
    (∫ v : Fin m → Fin d → ℝ,schurRandomTraceCenter v p ∂gaussianSample d m) =
      2*(d : ℝ)⁻¹^2*((m : ℝ)*
        mpMomentFunctional (gramFiniteFeatureAspect d m)
          (p.comp (C (gramFiniteFeatureScale d)*X)) +
        gramActualPurePositivePolynomialMoment d m p +
        gramActualIndependentPositiveStripMoment (2*p.natDegree+3) d m γ p) := by
  unfold schurRandomTraceCenter
  rw [integral_const_mul,integral_offdiagGram_polynomial_trace_eq,
    offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect,
    gramFiniteLeadingPolynomialMoment_eq_functional hd,
    gramFinitePositiveDefectPolynomialMoment_eq_complete_independent d m hd hcal]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `tight_window` -/

section

/-!
# A tighter off-diagonal Gram window

A stronger Chebyshev growth detector reuses the proved signed finite-Wick
moment estimates. The resulting tighter window reserves spectral room for
the finite coordinate-rotation transfer to the full trace-free Gram matrix.
-/

open Matrix Polynomial Filter Topology MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.MPInverse
open Quantitative

private theorem tight_variance_positive_growth {x : ℝ} (hx : 4001/2000 ≤ x)
    (n : ℕ) : 0 ≤ (varianceChebyshev 1 n).eval x ∧
      (101/100 : ℝ)*(varianceChebyshev 1 n).eval x ≤
        (varianceChebyshev 1 (n+1)).eval x := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, varianceChebyshev_zero, varianceChebyshev_one,
      eval_one, eval_X]
    constructor <;> linarith
  | succ n ih =>
    have hn : (varianceChebyshev 1 n).eval x ≤
        (varianceChebyshev 1 (n+1)).eval x := by linarith only [ih.1,ih.2]
    have hp : 0 ≤ (varianceChebyshev 1 (n+1)).eval x := ih.1.trans hn
    refine ⟨hp,?_⟩
    rw [show n+1+1=n+2 by omega, varianceChebyshev_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,one_mul]
    have hm := mul_le_mul_of_nonneg_right hx hp
    linarith only [hm,ih.2,hp]

private theorem tight_variance_positive_lower {x : ℝ} (hx : 4001/2000 ≤ x)
    (n : ℕ) : (101/100 : ℝ)^n ≤ (varianceChebyshev 1 n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
      (tight_variance_positive_growth hx n).2

private theorem tight_variance_eval_negate (v x : ℝ) (n : ℕ) :
    (varianceChebyshev v n).eval (-x)=
      (-1 : ℝ)^n*(varianceChebyshev v n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [varianceChebyshev_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,ih0,ih1]
    rw [pow_succ (-1 : ℝ) n,show n+2=n+1+1 by omega,
      pow_succ (-1 : ℝ) (n+1),pow_succ (-1 : ℝ) n]
    ring

theorem tight_variance_abs_lower {x : ℝ} (hx : 4001/2000 ≤ |x|) (n : ℕ) :
    (101/100 : ℝ)^n ≤ |(varianceChebyshev 1 n).eval x| := by
  by_cases hx0 : 0 ≤ x
  · exact (tight_variance_positive_lower (by simpa only [abs_of_nonneg hx0] using hx) n).trans
      (le_abs_self _)
  · have hnx : 4001/2000 ≤ -x := by simpa only [abs_of_neg (lt_of_not_ge hx0)] using hx
    have hp := tight_variance_positive_lower hnx n
    have hid := tight_variance_eval_negate 1 (-x) n
    rw [neg_neg] at hid
    rw [hid,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hp.trans (le_abs_self _)

theorem tight_mpOrthogonal_eval_lower {γ x : ℝ} (hγ : 0 < γ)
    (hx : 2*Real.sqrt γ*(4001/4000 : ℝ) ≤ |x-(1+γ)|) (n : ℕ) :
    (Real.sqrt γ*(101/100 : ℝ))^n ≤ |(mpOrthogonal γ n).eval x| := by
  have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have harg : 4001/2000 ≤ |(Real.sqrt γ)⁻¹*(x-(1+γ))| := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_eq_div]
    apply (le_div_iff₀ hs).mpr
    nlinarith only [hx]
  have he : (varianceChebyshev γ n).eval (x-(1+γ))=
      (Real.sqrt γ)^n*(varianceChebyshev 1 n).eval ((Real.sqrt γ)⁻¹*(x-(1+γ))) := by
    rw [varianceChebyshev_normalize γ hγ n]
    simp only [eval_mul,eval_C,eval_comp,eval_X]
  simp only [mpOrthogonal,eval_comp,eval_sub,eval_X,eval_C]
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg hs.le _),mul_pow]
  exact mul_le_mul_of_nonneg_left (tight_variance_abs_lower harg n)
    (pow_nonneg hs.le n)

theorem tight_mpOrthogonal_norm_lower {m : ℕ} {A : Mat m} (hA : A.IsSymm)
    {γ : ℝ} (hγ : 0 < γ) (n : ℕ)
    (hfail : ¬QFBound (A-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(4001/4000 : ℝ))) :
    (Real.sqrt γ*(101/100 : ℝ))^n ≤ ‖aeval A (mpOrthogonal γ n)‖ := by
  by_contra hn
  apply hfail
  apply shifted_qfBound_of_spectrum hA
  intro x hx
  by_contra hout
  have hlow := tight_mpOrthogonal_eval_lower hγ (le_of_lt (lt_of_not_ge hout)) n
  have hup := abs_polynomial_eval_le_norm_aeval hA (mpOrthogonal γ n) hx
  exact (not_le.mp hn).not_ge (hlow.trans hup)

theorem finite_mp_window_implies_tight {m : ℕ} {A : Mat m} {a γ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hdef : 1-a ≤ 1/4000) (hγ : 1/4 ≤ γ)
    (hwin : QFBound (a⁻¹ • A-(1+γ/a) • (1 : Mat m))
      (2*Real.sqrt (γ/a)*(4001/4000 : ℝ))) :
    QFBound (A-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ)) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hν : 0 ≤ γ/a := div_nonneg hγ0 ha.le
  have he : (a*Real.sqrt (γ/a))^2=a*γ := by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [ne_of_gt ha]
  have hs : a*Real.sqrt (γ/a) ≤ Real.sqrt γ := by
    apply (sq_le_sq₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [he,Real.sq_sqrt hγ0]
    exact mul_le_of_le_one_left hγ0 ha1
  have hhalf : (1/2 : ℝ) ≤ Real.sqrt γ := by
    nlinarith [Real.sq_sqrt hγ0,Real.sqrt_nonneg γ]
  have hcenter : a*(1+γ/a)=a+γ := by
    field_simp [ne_of_gt ha]
  have hscaled := hwin.smul a
  rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ (ne_of_gt ha),one_smul,hcenter,
    abs_of_pos ha] at hscaled
  have hI : QFBound (1 : Mat m) 1 := by
    refine ⟨Matrix.isSymm_one,?_⟩
    intro x
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    simpa only [Matrix.one_mulVec,one_mul,abs_of_nonneg hx] using (le_rfl : x ⬝ᵥ x ≤ x ⬝ᵥ x)
  have hsum := hscaled.add (hI.smul (a-1))
  have hid : A-(a+γ) • (1 : Mat m)+(a-1) • (1 : Mat m)=A-(1+γ) • (1 : Mat m) := by module
  rw [hid,abs_of_nonpos (show a-1 ≤ 0 by linarith),mul_one] at hsum
  apply hsum.mono
  nlinarith only [hs,hhalf,hdef]

theorem tight_finiteMPOrthogonal_norm_lower {m : ℕ} {A : Mat m}
    (hA : A.IsSymm) {a γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hdef : 1-a ≤ 1/4000) (hγ : 1/4 ≤ γ) (n : ℕ)
    (hfail : ¬QFBound (A-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))) :
    (a*Real.sqrt (γ/a)*(101/100 : ℝ))^n ≤ ‖aeval A (finiteMPOrthogonal a γ n)‖ := by
  have hν : 0 < γ/a := div_pos (by linarith) ha
  have hscaled : ¬QFBound (a⁻¹ • A-(1+γ/a) • (1 : Mat m))
      (2*Real.sqrt (γ/a)*(4001/4000 : ℝ)) := by
    intro hwin
    exact hfail (finite_mp_window_implies_tight ha ha1 hdef hγ hwin)
  have hh := tight_mpOrthogonal_norm_lower (hA.smul a⁻¹) hν n hscaled
  have hm := mul_le_mul_of_nonneg_left hh (pow_nonneg ha.le n)
  rw [finiteMPOrthogonal_aeval,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg ha.le n)]
  simpa only [mul_pow,mul_assoc] using hm

end EllipsoidFitting.Graph.MPInverse

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

theorem eventually_offdiagGram_detector_normalized_moment_le (K : ℝ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 → 1 ≤ n →
      5005*Real.log (d : ℝ) ≤ n → (n : ℝ) ≤ K*Real.log (d : ℝ) →
      offdiagGramFiniteOrthogonalSquareWickMoment d m (gramFiniteFeatureScale d) γ n /
        ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n)) ≤
          1/(4*(d : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop (2000 : ℕ),
    eventually_gramActualPurePositiveDetector_ratio_le K,
    eventually_gramActualIndependentPositiveStripMoment_ratio_le K]
    with d hd hpure hmarked m n γ hcal hγ0 hγ1 hn hl hu
  let a := gramFiniteFeatureScale d
  let p := finiteMPOrthogonal a γ n
  let D := finiteMPHighDefectCutoff K n
  let A : ℝ := (a*γ)^n
  let r : ℝ := (1001/1000 : ℝ)^(2*n)
  have hscale := finite_mp_scale_parameters hd hγ0 hγ1
  change 0 < a ∧ _ at hscale
  have hA : 0 < A := pow_pos (mul_pos hscale.1 (by linarith)) _
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1001/1000)
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdR : (2000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hm : 0 < m := by
    by_contra hh
    have hm0 : m=0 := by omega
    simp only [hm0,Nat.cast_zero,zero_div,mul_zero] at hcal
    linarith
  have hD : 3 ≤ D := by dsimp only [D,finiteMPHighDefectCutoff]; omega
  have hsplit : offdiagGramFiniteOrthogonalSquareWickMoment d m a γ n =
      gramFiniteLeadingPolynomialMoment d m (p^2) +
        ((gramActualPurePositivePolynomialMoment d m (p^2) +
          gramActualMarkedLowPolynomialMoment d m D (p^2)) +
          gramFiniteHighDefectPolynomialMoment d m D (p^2)) := by
    change (∑j∈Finset.range ((p^2).natDegree+1),(p^2).coeff j*offdiagGramTraceWickMoment j d m)=_
    rw [offdiagGramPolynomialWickMoment_eq_finite_leading_add_defect,
      gramFinitePositiveDefectPolynomialMoment_eq_low_add_high d m (by omega : 1 ≤ D),
      gramFiniteLowPositiveDefectPolynomialMoment_eq_pure_add_marked d m D hD]
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hh := (div_le_iff₀ (sq_pos_of_ne_zero hd0)).mp
      (show (m : ℝ)/(d : ℝ)^2 ≤ 1 by linarith)
    simpa only [one_mul] using hh
  have hlead : gramFiniteLeadingPolynomialMoment d m (p^2)/(A*r) ≤
      1/(16*(d : ℝ)^2) := by
    calc
      _ ≤ (5*(m : ℝ)*A)/(A*r) := div_le_div_of_nonneg_right
        (gramFiniteLeadingDetectorMoment_le hd hcal hγ0 hγ1 n) (mul_pos hA hr0).le
      _ = 5*(m : ℝ)/r := by field_simp [hA.ne']
      _ ≤ _ := finite_mp_leading_ratio_le (by omega : 80 ≤ d) hmR hl
  have hP : gramActualPurePositivePolynomialMoment d m (p^2)/(A*r) ≤
      1/(16*(d : ℝ)^2) :=
    (div_le_div_of_nonneg_right (le_abs_self _) (mul_pos hA hr0).le).trans
      (hpure m n γ hm hn hcal hγ0 hγ1 hl hu)
  have hM : gramActualMarkedLowPolynomialMoment d m D (p^2)/(A*r) ≤
      1/(16*(d : ℝ)^2) := by
    apply (div_le_div_of_nonneg_right (le_abs_self _) (mul_pos hA hr0).le).trans
    dsimp only [A,p,a,r]
    rw [gramActualMarkedLowPolynomialMoment_eq_independent D d m (by omega) hcal]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact hmarked D m j γ hm hcal hγ0 hγ1
      (by simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using hl) hu
  have hH : gramFiniteHighDefectPolynomialMoment d m D (p^2)/(A*r) ≤
      1/(16*(d : ℝ)^2) := by
    have hhigh : |gramFiniteHighDefectPolynomialMoment d m D (p^2)|/A ≤
        (d : ℝ)^(-8 : ℤ) :=
      abs_gramFiniteHighDefectDetectorMoment_at_cutoff_le hd hcal hγ0 hγ1 hn hu
    have hd1 : (1 : ℝ) ≤ d := by linarith
    have h6 : (16 : ℝ) ≤ (d : ℝ)^6 :=
      (show (16 : ℝ) ≤ d by linarith).trans (le_self_pow₀ hd1 (by decide : 6≠0))
    have hden : 16*(d : ℝ)^2 ≤ (d : ℝ)^8 := by
      have hh := mul_le_mul_of_nonneg_right h6 (sq_nonneg (d : ℝ))
      nlinarith only [hh,show (d : ℝ)^6*(d : ℝ)^2=(d : ℝ)^8 by ring]
    calc
      _ = (_/A)/r := by rw [div_div]
      _ ≤ (|gramFiniteHighDefectPolynomialMoment d m D (p^2)|/A)/r :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hA.le) hr0.le
      _ ≤ |gramFiniteHighDefectPolynomialMoment d m D (p^2)|/A :=
        div_le_self (div_nonneg (abs_nonneg _) hA.le) hr
      _ ≤ (d : ℝ)^(-8 : ℤ) := hhigh
      _ ≤ _ := by
        simpa only [_root_.zpow_neg,zpow_ofNat,one_div] using
          div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
            (by positivity : (0 : ℝ) < 16*(d : ℝ)^2) hden
  change _/(A*r) ≤ _
  rw [hsplit,add_div,add_div,add_div]
  have he : 1/(4*(d : ℝ)^2) = 4*(1/(16*(d : ℝ)^2)) := by ring
  rw [he]
  linarith only [hlead,hP,hM,hH]

end EllipsoidFitting.Graph.CompressedLiftGram

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

theorem tight_detector_gain {n : ℕ} (hn : 500 ≤ n) :
    8*(1001/1000 : ℝ)^(2*n) ≤ (101/100 : ℝ)^(2*n) := by
  have hBern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9/1001) (2*n)
  have hnR : (500 : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : (8 : ℝ) ≤ (1010/1001 : ℝ)^(2*n) := by
    norm_num only [show (1 : ℝ)+9/1001=1010/1001 by norm_num] at hBern
    push_cast at hBern
    linarith only [hBern,hnR]
  calc
    _ ≤ (1010/1001 : ℝ)^(2*n)*(1001/1000 : ℝ)^(2*n) :=
      mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num

theorem offdiagGram_tight_window_failure_le_of_normalized_moment
    {d m n : ℕ} (hd : 4000 ≤ d) (hn : 500 ≤ n) {γ : ℝ}
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hmoment : offdiagGramFiniteOrthogonalSquareWickMoment d m (gramFiniteFeatureScale d) γ n /
      ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n)) ≤
        1/(4*(d : ℝ)^2)) :
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤ ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
  let a := gramFiniteFeatureScale d
  let p := finiteMPOrthogonal a γ n
  let B : ℝ := (a*Real.sqrt (γ/a)*(101/100 : ℝ))^n
  let M := fun v : Fin m → Fin d → ℝ => aeval (offdiagGram v) p
  have hscale := finite_mp_scale_parameters (by omega : 2000 ≤ d) hγ0 hγ1
  change 0 < a ∧ _ at hscale
  have hγ : 0 < γ := by linarith
  have hB : 0 < B := pow_pos (mul_pos
    (mul_pos hscale.1 (Real.sqrt_pos.mpr (div_pos hγ hscale.1))) (by norm_num)) _
  have hden : 0 < B^2 := sq_pos_of_pos hB
  have hdR : (4000 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have hdef : 1-a ≤ 1/4000 := by
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 4000) hdR
    norm_num at hi
    change 1-(1-(d : ℝ)⁻¹) ≤ _
    linarith only [hi]
  have hpoly (i j : Fin m) : IsPolyFn (fun v => M v i j) := offdiagGram_polynomial_isPolyFn p i j
  have hnorm := integrable_polynomial_matrix_norm_pow M hpoly 2
  have htrace := (IsPolyFn.trace_pow hpoly 2).integrable
  have hpoint (v : Fin m → Fin d → ℝ) : ‖M v‖^2 ≤ ((M v)^2).trace := by
    simpa only [show 2*1=2 by decide] using
      norm_even_le_symmetric_trace (offdiagGram_polynomial_isSymm v p) (show 0 < 1 by decide)
  have hsub (v : Fin m → Fin d → ℝ)
      (hv : ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(2001/2000 : ℝ))) : 1 ≤ ‖M v‖^2/B^2 := by
    apply (le_div_iff₀ hden).mpr
    simpa only [one_mul] using pow_le_pow_left₀ hB.le
      (tight_finiteMPOrthogonal_norm_lower (offdiagGram_isSymm v)
        hscale.1 hscale.2.1 hdef hγ0 n hv) 2
  have hmarkov : gaussianSample d m {v | ¬QFBound
      (offdiagGram v-(1+γ) • (1 : Mat m)) (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤
      ENNReal.ofReal (offdiagGramFiniteOrthogonalSquareWickMoment d m a γ n/B^2) := by
    calc
      _ ≤ ENNReal.ofReal (∫v, ‖M v‖^2/B^2 ∂gaussianSample d m) :=
        (hnorm.div_const _).measure_le_integral
          (Filter.Eventually.of_forall (fun v => div_nonneg (sq_nonneg _) hden.le)) hsub
      _ ≤ ENNReal.ofReal ((∫v, ((M v)^2).trace ∂gaussianSample d m)/B^2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div]
        exact div_le_div_of_nonneg_right (integral_mono hnorm htrace hpoint) hden.le
      _ = _ := by rw [integral_offdiagGram_finite_orthogonal_square_trace_eq]
  apply hmarkov.trans
  apply ENNReal.ofReal_le_ofReal
  have hν : 0 ≤ γ/a := div_nonneg hγ.le hscale.1.le
  have hv : (a*Real.sqrt (γ/a))^2=a*γ := by
    rw [mul_pow,Real.sq_sqrt hν]
    field_simp [hscale.1.ne']
  have hBsq : B^2=(a*γ)^n*(101/100 : ℝ)^(2*n) := by
    dsimp only [B]
    rw [←pow_mul,show n*2=2*n by omega,pow_mul,mul_pow,hv,mul_pow,←pow_mul]
  rw [hBsq]
  have hA : 0 < (a*γ)^n := pow_pos (mul_pos hscale.1 hγ) _
  have hold : 0 < (1001/1000 : ℝ)^(2*n) := by positivity
  have hnew : 0 < (101/100 : ℝ)^(2*n) := by positivity
  have hM := (div_le_iff₀ (mul_pos hA hold)).mp hmoment
  apply (div_le_iff₀ (mul_pos hA hnew)).mpr
  have hgain := mul_le_mul_of_nonneg_left (tight_detector_gain hn) hA.le
  calc
    _ ≤ (1/(4*(d : ℝ)^2))*((a*γ)^n*(1001/1000 : ℝ)^(2*n)) := hM
    _ = (1/(32*(d : ℝ)^2)) *
        ((a*γ)^n*(8*(1001/1000 : ℝ)^(2*n))) := by field_simp [hd0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)

theorem eventually_offdiagGram_tight_window_failure_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤ ENNReal.ofReal (1/(32*(d : ℝ)^2)) := by
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog,eventually_ge_atTop (4000 : ℕ),
    eventually_offdiagGram_detector_normalized_moment_le (5006 : ℝ)]
    with d hlog hd hmoment m γ hcal hγ0 hγ1
  let n : ℕ := Nat.ceil (5005*Real.log (d : ℝ))
  have hl : 5005*Real.log (d : ℝ) ≤ n := Nat.le_ceil _
  have hn : 500 ≤ n := by
    have hr : (500 : ℝ) ≤ n := by linarith only [hl,hlog]
    exact_mod_cast hr
  have hu : (n : ℝ) ≤ 5006*Real.log (d : ℝ) := by
    have hc : (n : ℝ) ≤ 5005*Real.log (d : ℝ)+1 :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ 5005*Real.log (d : ℝ))).le
    linarith only [hc,hlog]
  exact offdiagGram_tight_window_failure_le_of_normalized_moment hd hn hγ0 hγ1
    (hmoment m n γ hcal hγ0 hγ1 (by omega) hl hu)

end EllipsoidFitting.Graph.CompressedLiftGram

end
