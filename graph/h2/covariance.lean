import graph.h2.centered_generated_label_equiv
import graph.polynomial.matrix_norm_moments

/-!
# Covariance

This module collects the following parts, each in its own section:

- `covariance_eighth_moment`: A fixed eighth moment for the actual iid covariance
- `covariance_norm_eventual`: A proved constant covariance window for the genuine H₂ matrix
-/

/-! ## `covariance_eighth_moment` -/

section

/-! # A fixed eighth moment for the actual iid covariance

Centering removes every isolated trace position. Hence its genuine row
classes satisfy R≤4 and its cyclic incidence classes satisfy R+C≤9.
The full actual eighth moment is therefore at most a fixed constant/d³.
No logarithmic-degree entropy estimate or spectral premise is used.
-/

open MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.H2Covariance
open InitialWrapHermite OriginalEstimatesProof Wick

noncomputable def h2EighthWickConstant : ℕ:=Nat.card (CenteredH2RawPairing 8)

 theorem h2CenteredConfiguration_eight_card_le {d m : ℕ} (hd : 1≤ d) (hm : m≤ d^2) :
    Nat.card (CenteredH2TraceWickConfiguration 8 d m)≤ h2EighthWickConstant*d^13:=by
  rw [h2CenteredConfiguration_card]
  calc
    _≤∑_P : CenteredH2RawPairing 8,d^13:=by
      apply Finset.sum_le_sum
      intro P _
      have hrow:=centered_h2RowCount_le_half P.val P.property
      have hvertex:=h2_generated_incidence_vertex_bound P.val (by norm_num : 0 < 8)
      have hexp:2*h2RowCount P.val+h2CircleCount P.val≤13:=by omega
      calc
        _≤(d^2)^h2RowCount P.val*d^h2CircleCount P.val:=by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
        _=d^(2*h2RowCount P.val+h2CircleCount P.val):=by rw [←pow_mul,←pow_add]
        _≤ d^13:=Nat.pow_le_pow_right hd hexp
    _=h2EighthWickConstant*d^13:=by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h2EighthWickConstant,
        Nat.card_eq_fintype_card,Nat.cast_id]

 theorem integral_centeredH2Gram_trace_eight_le {d m : ℕ} (hd : 0 < d) (hm : m≤ d^2) :
    (∫v : Fin m→ Fin d→ℝ,(centeredH2Gram v^8).trace ∂gaussianSample d m)≤
      (h2EighthWickConstant : ℝ)/(d : ℝ)^3:=by
  rw [integral_centeredH2Gram_trace_pow_pos (by norm_num : 0 < 8)]
  have hc : (Nat.card (CenteredH2TraceWickConfiguration 8 d m) : ℝ)≤
      (h2EighthWickConstant : ℝ)*(d : ℝ)^13:=by
    exact_mod_cast h2CenteredConfiguration_eight_card_le (by omega : 1≤ d) hm
  have hd0 : (d : ℝ)≠0:=by exact_mod_cast hd.ne'
  calc
    _≤((h2EighthWickConstant : ℝ)*(d : ℝ)^13)*(d : ℝ)⁻¹^(2*8):=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _=_:=by rw [inv_pow];field_simp [hd0]

 theorem centeredH2Gram_isSymm {d m : ℕ} (v : Fin m→ Fin d→ℝ) :
    (centeredH2Gram v).IsSymm:=by
  ext a b
  simp only [Matrix.transpose_apply,centeredH2Gram,centeredH2Entry]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  exact if_congr eq_comm rfl rfl

 theorem integral_centeredH2Gram_norm_eight_le {d m : ℕ} (hd : 0 < d) (hm : m≤ d^2) :
    (∫v : Fin m→ Fin d→ℝ,‖centeredH2Gram v‖^8 ∂gaussianSample d m)≤
      (h2EighthWickConstant : ℝ)/(d : ℝ)^3:=by
  have hn:=integrable_polynomial_matrix_norm_pow
    (fun v : Fin m→ Fin d→ℝ=>centeredH2Gram v) centeredH2Gram_isPolyFn 8
  have ht : Integrable (fun v : Fin m→ Fin d→ℝ=>(centeredH2Gram v^8).trace) (gaussianSample d m):=
    (IsPolyFn.trace_pow centeredH2Gram_isPolyFn 8).integrable
  apply (integral_mono hn ht (fun v=>?_)).trans (integral_centeredH2Gram_trace_eight_le hd hm)
  exact norm_even_le_symmetric_trace (centeredH2Gram_isSymm v) (by norm_num : 0 < 4)

 theorem centeredH2Gram_norm_failure_le {d m : ℕ} (hd : 0 < d) (hm : m≤ d^2) :
    gaussianSample d m {v | 1 < ‖centeredH2Gram v‖}≤
      ENNReal.ofReal ((h2EighthWickConstant : ℝ)/(d : ℝ)^3):=by
  have hn:=integrable_polynomial_matrix_norm_pow
    (fun v : Fin m→ Fin d→ℝ=>centeredH2Gram v) centeredH2Gram_isPolyFn 8
  have hmark:=mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun v=>pow_nonneg (norm_nonneg (centeredH2Gram v)) 8)) hn 1
  have hb : (gaussianSample d m).real {v | 1≤‖centeredH2Gram v‖^8}≤
      (h2EighthWickConstant : ℝ)/(d : ℝ)^3:=by
    simpa only [one_mul] using hmark.trans (integral_centeredH2Gram_norm_eight_le hd hm)
  calc
    _≤ gaussianSample d m {v | 1≤‖centeredH2Gram v‖^8}:=by
      apply measure_mono
      intro v hv
      change 1 < ‖centeredH2Gram v‖ at hv
      exact one_le_pow₀ hv.le
    _=ENNReal.ofReal ((gaussianSample d m).real {v | 1≤‖centeredH2Gram v‖^8}):=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _≤_:=ENNReal.ofReal_le_ofReal hb

end EllipsoidFitting.Graph.H2Covariance

end

/-! ## `covariance_norm_eventual` -/

section

/-! # A proved constant covariance window for the genuine H₂ matrix

The actual eighth-moment count yields a uniform inverse-square failure
bound for ∥H₂ᵀH₂∥≤2. This is a coarse covariance bound derived from the iid
coordinates, without an assumed upper window for the full feature Gram.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.H2Covariance
open OriginalEstimatesProof

 theorem h2Gram_norm_le_two_of_centered {d m : ℕ} (hd : 0 < d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) (hγ0 : 0≤γ) (hγ1 : γ≤3/4)
    (v : Fin m→ Fin d→ℝ) (hv : ‖centeredH2Gram v‖≤1) :
    ‖h2Gram v‖≤2:=by
  let : Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  have hcoeff : 2*(m : ℝ)/(d : ℝ)^2=γ:=by
    calc _=2*((m : ℝ)/(d : ℝ)^2):=by ring
         _=γ:=hcal
  have he : h2Gram v=centeredH2Gram v+γ•(1 : Mat d):=by
    rw [centeredH2Gram_eq,hcoeff]
    abel
  calc
    _≤‖centeredH2Gram v‖+‖γ•(1 : Mat d)‖:=by rw [he];exact norm_add_le _ _
    _≤1+γ:=by
      rw [norm_smul,Real.norm_of_nonneg hγ0,norm_one,mul_one]
      exact add_le_add hv le_rfl
    _≤2:=by linarith

 theorem eventually_h2Gram_norm_failure_le :
    ∀ᶠ d : ℕ in atTop,∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 0≤γ → γ≤3/4 →
      gaussianSample d m {v | 2 < ‖h2Gram v‖}≤ ENNReal.ofReal (1/(16*(d : ℝ)^2)):=by
  filter_upwards [eventually_ge_atTop (max 1 (16*h2EighthWickConstant))] with d hd m γ hcal hγ0 hγ1
  have hdpos : 0 < d:=by omega
  have hdR : (0 : ℝ) < d:=by exact_mod_cast hdpos
  have hd0 : (d : ℝ)≠0:=hdR.ne'
  have hmR : (m : ℝ)≤(d : ℝ)^2:=by
    have hr : (m : ℝ)/(d : ℝ)^2≤1:=by linarith
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdR)).mp hr
  have hm : m≤ d^2:=by exact_mod_cast hmR
  have hc : (16 : ℝ)*h2EighthWickConstant≤ d:=by
    exact_mod_cast (show 16*h2EighthWickConstant≤ d by omega)
  calc
    _≤ gaussianSample d m {v | 1 < ‖centeredH2Gram v‖}:=by
      apply measure_mono
      intro v hv
      change 2 < ‖h2Gram v‖ at hv
      change 1 < ‖centeredH2Gram v‖
      by_contra hn
      exact (not_lt_of_ge (h2Gram_norm_le_two_of_centered hdpos hcal hγ0 hγ1 v (le_of_not_gt hn))) hv
    _≤ ENNReal.ofReal ((h2EighthWickConstant : ℝ)/(d : ℝ)^3):=
      centeredH2Gram_norm_failure_le hdpos hm
    _≤_:=by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ (pow_pos hdR 3) (mul_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hdR))).mpr
      have hh:=mul_le_mul_of_nonneg_right hc (sq_nonneg (d : ℝ))
      nlinarith only [hh]

end EllipsoidFitting.Graph.H2Covariance

end
