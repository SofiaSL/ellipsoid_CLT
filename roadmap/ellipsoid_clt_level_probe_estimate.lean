import roadmap.ellipsoid_clt_level_probe_average
import roadmap.ellipsoid_clt_level_probe_sets

/-!
# Conditional loss estimates at an arbitrary fixed level

The explicit drift is accurate to the signed polynomial error plus a
cubic width remainder. Discarding the polynomial approximation gives
the rougher width estimate used before the stopping time.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow Spectral
open PilotWidth (SampleData sample_of_powers cutoffTime inverseWidth probeScale probeRadius
  length_of_close tilt_bound log_atTop)

variable {d : ℕ} {K : SectionCone (MatE d)} {B : ℝ}

open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

/-! ## Simplification of the averaged errors -/

private theorem lower_width (hδ : 0 < K.dimension) (hd : 1 ≤ (d:ℝ)) :
    1/(d:ℝ)^2 ≤ 1/K.dimension ∧ 1/K.dimension ≤ (inverseWidth K)^3 := by
  have hu := PilotWidth.dim_bound K
  have hd' : 0 < (d:ℝ) := by linarith
  refine ⟨one_div_le_one_div_of_le hδ hu,?_⟩
  rw [← sq_le_sq₀ (by positivity) (show 0 ≤ (inverseWidth K)^3 by unfold PilotWidth.inverseWidth;positivity),
    pow_right_comm,PilotWidth.inverseWidth,Real.sq_sqrt (by positivity)]
  field_simp
  exact hu.trans (pow_le_pow_right₀ hd (by decide))

variable (θ : ℝ)

private theorem center_le (hd : 1 ≤ (d:ℝ)) : ‖meanCenter θ d‖ ≤ 1+|drift θ| := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_one,Complex.norm_ofNat]
    norm_num
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
  exact div_le_self (abs_nonneg _) hd

private def meanConstant :=
  2004*Real.exp 2+4*profileSize θ+3*Real.exp 32+1+38+3*(1+|drift θ|)

private theorem meanError_le (hδ : 0 < K.dimension) (hd : 1 ≤ (d:ℝ)) (hp : 1 ≤ log d)
    (hc : meanConstant θ ≤ log d) :
    meanError θ K B ≤ 2*Real.exp 2*log d*(B/d) + log d^20*(inverseWidth K)^3 := by
  let p := log d
  let η := inverseWidth K
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  have hD : 0 < (d:ℝ) := by linarith
  have hp' : 0 < p := by unfold p;linarith
  obtain ⟨hl,hu⟩ := lower_width hδ hd
  have h1 : 1/(d:ℝ)^3 ≤ p^19*η^3 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd (by decide))).trans
      ((hl.trans hu).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)))
  have h2 : 1/(d:ℝ)^18 ≤ p^19*η^3 :=
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hd (by decide))).trans h1
  have h3 : p^10 / K.dimension ≤ p^19*η^3 := by
    rw [← mul_one_div]
    exact mul_le_mul (pow_le_pow_right₀ hp (by decide)) hu (by positivity) (by positivity)
  have h4 : η^3 ≤ p^19*η^3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp)
  have h5 : ‖meanCenter θ d‖ * (3/(d:ℝ)^18) ≤ 3*(1+|drift θ|)*(p^19*η^3) := by
    rw [show 3/(d:ℝ)^18 = 3*(1/(d:ℝ)^18) by ring]
    exact (mul_le_mul (center_le θ hd) (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (by positivity) (by positivity)).trans_eq (by ring)
  have h6 := mul_le_mul_of_nonneg_right hc (show 0 ≤ p^19*η^3 by positivity)
  unfold meanConstant at h6
  unfold meanError fixedError inversionError
  change _ ≤ 2*Real.exp 2*p*(B/d) + p^20*η^3
  have h7 := show 0 ≤ p^19*η^3 by positivity
  have hC := profileSize_pos θ
  linear_combination 38*h1 + h3/8 + h5 + h6 + (3*Real.exp 32+2*profileSize θ)*h4 + (7/8)*h7


/-- Fixed-level drift with explicit dependence on the signed polynomial
test. Paper: Coupling the pilot dimensions, Section 2, equations (4)–(5). -/
theorem refined :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Fin n → Fin d → ℝ) (l : ℕ),
      let K := prefixCone v l
      let T := cutoffTime K
      (d:ℝ)*log d^126 ≤ K.dimension → ∀ B : ℝ, 0 ≤ B → TypicalGap θ K B →
        |(∫ g, loss θ K T g ∂standardPointLaw d) -
          (1/2 + AngularCoefficient.drift (2*√2/(3*π)) θ/d)| ≤
          log d^2*B/d + log d^21*(inverseWidth K)^3 := by
  filter_upwards [log_atTop.eventually_ge_atTop 64000,log_atTop.eventually_ge_atTop (|θ|+4),
    log_atTop.eventually_ge_atTop (meanConstant θ),log_atTop.eventually_ge_atTop (2*Real.exp 2),
    eventually_ge_atTop 1000000] with d hp ha hc he hd
  intro n v l K T hl B hB hb
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hp' : 1 ≤ log d := by linarith
  have hd' : 0 < (d:ℝ) := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  refine (mean_loss_refined θ ha v l hd hp hl hB hb).trans
    ((meanError_le θ hδ hD hp' hc).trans (add_le_add ?_ ?_))
  · convert mul_le_mul_of_nonneg_right he (show 0 ≤ log d * (B/d) by positivity) using 1 <;> ring
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp' (by decide))
    (by unfold PilotWidth.inverseWidth;positivity)

/-! ## A bound independent of the mixed moment tests -/

private def coarseBound (K : SectionCone (MatE d)) :=
  4*(log d^6*inverseWidth K)^2*d + 1000*(2*log d)^6

open private RowVariation.line_bound from roadmap.ellipsoid_clt_row_profile

private theorem crude_gap {x : MatE d} (ha : |θ|+4 ≤ log d) (h : SampleData K x) :
    GapBound θ K x (coarseBound K) := by
  intro t ht u hu
  obtain ⟨v,hv⟩ := h.test
  obtain ⟨hδ,_,_,_,_,hr⟩ := h.parameters
  have hd := hv.dim
  have hp := h.large
  have hz : ‖RowVariation.line u‖ ≤ 2*log d := (RowVariation.line_bound _).trans (by linarith)
  have ht' := tilt_bound hv.hd (σ:=1) (by norm_num) hδ ht.1.le ht.2
  rw [one_mul] at ht'
  have h1 := correction_bound hv ha ht' hz
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hd] at h1
  have hs : |t*probeRadius K x| ≤ 2*log d := by
    have h0 : 0 ≤ probeRadius K x := by unfold PilotWidth.probeRadius;positivity
    rw [abs_of_nonneg (mul_nonneg ht.1.le h0),mul_comm]
    exact (mul_le_mul_of_nonneg_left ht.2 h0).trans hr
  have h2 := limitPoly_bound θ (by linarith) (by linarith) hz hs
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private theorem crude_size {D p η y c : ℝ} (hd : 0 < D) (hp : 1000000 ≤ p)
    (hη : 1/D ≤ η^2) (he : η ≤ 1) (hc : |c| ≤ p)
    (hy : |y - (1/2+c/D)| ≤ p^2*(4*(p^6*η)^2*D+1000*(2*p)^6)/D + p^21*η^3) :
    |1-2*y| ≤ p^60*η^2 := by
  have hp' : 1 ≤ p := by linarith
  have h1 : |c/D| ≤ p*η^2 := by
    rw [abs_div,abs_of_pos hd,div_eq_mul_one_div]
    exact mul_le_mul hc hη (by positivity) (by linarith)
  have h2 : |y - (1/2+c/D)| ≤ 64005*(p^21*η^2) := by
    refine hy.trans ?_
    rw [show p^2*(4*(p^6*η)^2*D+1000*(2*p)^6)/D =
      4*p^14*η^2+64000*p^8*(1/D) by field_simp;ring]
    have h3 (j : ℕ) (hj : j ≤ 21) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp' hj) (sq_nonneg η)
    linarith only [h3 14 (by decide),h3 8 (by decide),
      mul_le_mul_of_nonneg_left hη (show 0 ≤ p^8 by positivity),
      mul_le_mul_of_nonneg_left he (show 0 ≤ p^21*η^2 by positivity)]
  have h3 : 1000000*p^21 ≤ p^60 := calc
    _ ≤ p*p^21 := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = p^22 := by ring
    _ ≤ _ := pow_le_pow_right₀ hp' (by decide)
  have h4 : |c/D| ≤ p^21*η^2 := h1.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hp' (by decide)) (sq_nonneg _))
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith only [h2,h4,mul_le_mul_of_nonneg_right h3 (sq_nonneg η),
    show 0 ≤ p^21*η^2 by positivity]

/-- The rough conditional drift and escape estimates hold uniformly
over sufficiently wide capped cones. Paper: Coupling the pilot
dimensions, Section 2, first bullet after (5). -/
theorem truncation :
    ∀ᶠ d : ℕ in atTop, ∀ {n : ℕ} (v : Fin n → Fin d → ℝ) (l : ℕ),
      let K := prefixCone v l
      let T := cutoffTime K
      (d:ℝ)*log d^126 ≤ K.dimension →
        |1 - 2*∫ g, loss θ K T g ∂standardPointLaw d| ≤ log d^60*d/K.dimension ∧
          escapeProbability θ K T ≤ 1/(d:ℝ)^8 := by
  filter_upwards [refined θ,escape θ,log_atTop.eventually_ge_atTop 1000000,
    log_atTop.eventually_ge_atTop (|θ|+4),log_atTop.eventually_ge_atTop |drift θ|,
    eventually_ge_atTop 4] with d hr he hp ha hc hd
  intro n v l K T hl
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd' : 0 < (d:ℝ) := by linarith
  have hp' : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hl
  have hb : TypicalGap θ K (coarseBound K) := by
    refine ⟨univ,MeasurableSet.univ,by simp,?_⟩
    intro x _ hx h1 h2
    exact crude_gap θ ha (sample_of_powers v l hd (by linarith) hl
      (length_of_close hD (by linarith) hl hx) h2 h1)
  have hu := hr v l hl _ (by unfold coarseBound;positivity) hb
  have hη : 1/(d:ℝ) ≤ (inverseWidth K)^2 := by
    rw [PilotWidth.inverseWidth,sq_sqrt (by positivity)]
    field_simp
    exact PilotWidth.dim_bound K
  have h := (probeScale hd (by linarith) hl).upper
  have hh := crude_size hd' hp hη h hc hu
  rw [PilotWidth.inverseWidth,sq_sqrt (by positivity),← mul_div_assoc] at hh
  exact ⟨hh,(he v l hl).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hD (by decide)))⟩

end EllipsoidFitting.CriticalCLT.Level
