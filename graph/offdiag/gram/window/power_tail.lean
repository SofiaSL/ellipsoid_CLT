import graph.offdiag.gram.tight_window
import graph.original.estimates_budgets

open Matrix Polynomial Filter Topology MeasureTheory
open scoped Classical BigOperators Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.CompressedLiftGram
open MPInverse OriginalEstimatesProof

/-- Retain the exponential detector gap instead of reducing it to a constant. -/
theorem tight_detector_dimension_gain {d n p : ℕ} (hd : 1 ≤ d)
    (hn : 1010*(p : ℝ)*Real.log (d : ℝ) ≤ n) :
    (d : ℝ)^p*(1001/1000 : ℝ)^(2*n) ≤ (101/100 : ℝ)^(2*n) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hc := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ)<1010/1001)
  norm_num only [inv_div, one_div] at hc
  have hc' : (9/1010 : ℝ) ≤ Real.log (1010/1001 : ℝ) := by norm_num at hc ⊢; linarith
  have hpow : (d : ℝ)^p ≤ (1010/1001 : ℝ)^(2*n) := by
    apply (Real.log_le_log_iff (pow_pos hdpos _) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    have hm := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 2*n by positivity)
    have hp := mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) hlogd
    nlinarith only [hm,hn,hp]
  calc
    _ ≤ (1010/1001 : ℝ)^(2*n)*(1001/1000 : ℝ)^(2*n) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [←mul_pow]; norm_num

/-- The normalized signed detector moment supplies any requested fixed
polynomial failure rate when its logarithmic degree retains the full gap. -/
theorem offdiagGram_tight_window_failure_pow_le_of_normalized_moment
    {d m n p : ℕ} (hd : 4000 ≤ d) {γ : ℝ}
    (hγ0 : 1/4 ≤ γ) (hγ1 : γ ≤ 3/4)
    (hdegree : 1010*(p : ℝ)*Real.log (d : ℝ) ≤ n)
    (hmoment : offdiagGramFiniteOrthogonalSquareWickMoment d m (gramFiniteFeatureScale d) γ n /
      ((gramFiniteFeatureScale d*γ)^n*(1001/1000 : ℝ)^(2*n)) ≤
        1/(4*(d : ℝ)^2)) :
    gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
      (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤ ENNReal.ofReal (1/(d : ℝ)^p) := by
  let a := gramFiniteFeatureScale d
  let detector := finiteMPOrthogonal a γ n
  let B : ℝ := (a*Real.sqrt (γ/a)*(101/100 : ℝ))^n
  let M := fun v : Fin m → Fin d → ℝ => aeval (offdiagGram v) detector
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
  have hpoly (i j : Fin m) : IsPolyFn (fun v => M v i j) := offdiagGram_polynomial_isPolyFn detector i j
  have hnorm := integrable_polynomial_matrix_norm_pow M hpoly 2
  have htrace := (IsPolyFn.trace_pow hpoly 2).integrable
  have hpoint (v : Fin m → Fin d → ℝ) : ‖M v‖^2 ≤ ((M v)^2).trace := by
    simpa only [show 2*1=2 by decide] using
      norm_even_le_symmetric_trace (offdiagGram_polynomial_isSymm v detector) (show 0 < 1 by decide)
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
  have hsmall : 1/(4*(d : ℝ)^2) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg ((d : ℝ)-1)]
  have hgain := tight_detector_dimension_gain (p:=p) (by omega : 1≤ d) hdegree
  apply (div_le_div_iff₀ (mul_pos hA hnew) (pow_pos hdpos p)).mpr
  calc
    _ ≤ (1/(4*(d : ℝ)^2))*((a*γ)^n*(1001/1000 : ℝ)^(2*n))*(d : ℝ)^p :=
      mul_le_mul_of_nonneg_right hM (pow_nonneg hdpos.le p)
    _ ≤ ((a*γ)^n*(1001/1000 : ℝ)^(2*n))*(d : ℝ)^p := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hdpos.le p)
      exact mul_le_of_le_one_left (by positivity) hsmall
    _ = (a*γ)^n*((d : ℝ)^p*(1001/1000 : ℝ)^(2*n)) := by ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hgain hA.le

/-- Every fixed inverse power of dimension is available for the actual
tight off-diagonal MP window. The threshold in d may depend on that power. -/
theorem eventually_offdiagGram_tight_window_failure_pow_le (p : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ : ℝ),
      2*((m : ℝ)/(d : ℝ)^2)=γ → 1/4 ≤ γ → γ ≤ 3/4 →
      gaussianSample d m {v | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(2001/2000 : ℝ))} ≤ ENNReal.ofReal (1/(d : ℝ)^p) := by
  let K : ℝ := 5005+1010*p
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlog : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog,eventually_ge_atTop (4000 : ℕ),
    eventually_offdiagGram_detector_normalized_moment_le (K+1)]
    with d hlog hd hmoment m γ hcal hγ0 hγ1
  let n : ℕ := Nat.ceil (K*Real.log (d : ℝ))
  have hnK : K*Real.log (d : ℝ) ≤ n := Nat.le_ceil _
  have hl : 5005*Real.log (d : ℝ) ≤ n := by
    dsimp only [K] at hnK
    nlinarith only [hnK,hlog,Nat.cast_nonneg p (α:=ℝ)]
  have hn : 1 ≤ n := by
    have hr : (1 : ℝ) ≤ n := by linarith only [hl,hlog]
    exact_mod_cast hr
  have hu : (n : ℝ) ≤ (K+1)*Real.log (d : ℝ) := by
    have hc : (n : ℝ) ≤ K*Real.log (d : ℝ)+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hK (by linarith))).le
    nlinarith only [hc,hlog]
  have hdegree : 1010*(p : ℝ)*Real.log (d : ℝ) ≤ n := by
    dsimp only [K] at hnK
    nlinarith only [hnK,hlog]
  exact offdiagGram_tight_window_failure_pow_le_of_normalized_moment hd hγ0 hγ1 hdegree
    (hmoment m n γ hcal hγ0 hγ1 hn hl hu)

/-- The same decay holds on the original window used in the insertion
estimate, uniformly along every admissible calibrated family. -/
theorem eventually_offdiagGram_original_window_failure_pow_le
    {ε : ℝ} {a : ℕ} {m : ℕ → ℕ} {γ : ℕ → ℝ}
    (h : AdmissibleFamily ε a m γ) (p : ℕ) :
    ∀ᶠ d : ℕ in atTop,
      gaussianSample d (m d) {v | ¬QFBound
        (offdiagGram v-(1+γ d) • (1 : Mat (m d)))
        (2*Real.sqrt (γ d)*(1001/1000 : ℝ))} ≤ ENNReal.ofReal (1/(d : ℝ)^p) := by
  filter_upwards [eventually_offdiagGram_tight_window_failure_pow_le p,
    h.calibrated,h.aspect_range] with d ht hc hw
  have hcal : 2*((m d : ℝ)/(d : ℝ)^2)=γ d := by
    rw [hc,aspect]
    ring
  apply (measure_mono (μ:=gaussianSample d (m d)) ?_).trans
    (ht (m d) (γ d) hcal hw.1 hw.2)
  intro v hv hg
  apply hv
  exact hg.mono (mul_le_mul_of_nonneg_left (by norm_num)
    (by positivity : 0 ≤ 2*Real.sqrt (γ d)))

end EllipsoidFitting.Graph.CompressedLiftGram
