import Ellipsoid.CLT.level_probe_estimate

/-! # The Gaussian multiplier and the one-row comparison -/

noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow RowVariation Spectral

variable {d : ℕ} {K : SectionCone (MatE d)} {B : ℝ}

private def rootError (d : ℕ) (u : ℝ) :=
  ‖gaussianMultiplier u d - (1 - phaseFactor d u/2 - (phaseFactor d u)^2/8)‖

open private sqrt_second_order from Ellipsoid.CLT.coefficient

theorem phaseFactor_eq (d : ℕ) (u : ℝ) : phaseFactor d u = 2*Complex.I*u/d := by
  rw [phaseFactor,Complex.ofReal_div,Complex.ofReal_natCast]
  ring

private theorem rootError_small (u : ℝ) :
    Tendsto (fun d : ℕ => (d:ℝ)^2 * rootError d u) atTop (𝓝 0) := by
  let a : ℂ := -Complex.I*u
  let t : ℕ → ℂ := fun d => 1 / (d : ℂ)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hne : ∀ᶠ d in atTop, t d ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact one_div_ne_zero (by exact_mod_cast hd.ne')
  have h := ((sqrt_second_order a ht hne).sub_const (-(a^2)/2)).norm
  rw [sub_self,norm_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hroot : (1 + 2 * a * t d) = 1 - 2 * Complex.I * u / (d : ℂ) := by
    dsimp [a,t]
    ring
  rw [hroot,rootError,← Complex.norm_natCast d,← norm_pow,← norm_mul]
  congr 1
  rw [phaseFactor_eq,gaussianMultiplier]
  dsimp [a,t]
  field_simp
  ring

private theorem compare_algebra (a x b z m f c : ℂ) (h : c = 1/2+b) :
    a - (m*x+(1-m)*z) + f*b*x =
      ((a-x+f*(c+f/8)*x) - (m-(1-f/2-f^2/8))*x) - (1-m)*z := by
  rw [h]
  ring

private theorem compare_rankOne (u : ℝ) (hd : 0 < d)
    (ha : atomThreshold d ≤ K.dimension) (ht : 0 ≤ cutoffTime K)
    (hesc : escapeProbability K (cutoffTime K) ≤ 1/(d:ℝ)^8)
    (hm : ‖Level.weightedMean 4 K u - (Level.meanCenter 4 d + phaseFactor d u/8)*K.characteristic (u/d)‖ ≤
      Level.meanError 4 K B) :
    ‖comparisonError K u‖ ≤
      2*(1/(d:ℝ)^8) + 2*|u|/d * Level.meanError 4 K B + rootError d u + (3+2*|u|)*(2/(d:ℝ)^4) := by
  let f := phaseFactor d u
  let c := Level.meanCenter 4 d
  let χ := K.characteristic (u/d)
  let a := ∫ g, rankOneStep K u g ∂standardPointLaw d
  have h1 : ‖a-χ+f*(c+f/8)*χ‖ ≤ 2*(1/(d:ℝ)^8)+2*|u|/d*Level.meanError 4 K B := by
    rw [show a-χ+f*(c+f/8)*χ = (a-χ+f*Level.weightedMean 4 K u) -
      f*(Level.weightedMean 4 K u-(c+f/8)*χ) by ring]
    refine (norm_sub_le _ _).trans (add_le_add ((rankOneStep_approx K u ht).trans
      (mul_le_mul_of_nonneg_left hesc (by norm_num))) ?_)
    rw [norm_mul,show ‖f‖ = 2*|u|/d by
      rw [show f = _ from phaseFactor_eq d u,norm_div,norm_mul,norm_mul,Complex.norm_I,
        Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,mul_one]]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  rw [comparisonError,gaussian_reference,show 2*Complex.I*u*angularDrift/(d:ℂ)^2 =
    f*(angularDrift/d) by rw [show f = _ from phaseFactor_eq d u];ring,
    compare_algebra _ _ (angularDrift/d) _ _ _ (Level.meanCenter 4 d) rfl]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (K.characteristic_norm _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ K.zeroMass from measureReal_nonneg)]
  exact mul_le_mul (gaussianMultiplier_bound u hd) (polar_negligible K hd ha)
    measureReal_nonneg (by positivity)

open private Level.lower_width Level.meanConstant Level.meanError_le
  from Ellipsoid.CLT.level_probe_estimate

private theorem absorb_error {D p u ε η A R B : ℝ}
    (hd : 1 ≤ D) (hp : 4 ≤ p) (hu : 0 ≤ u) (hp1 : 2*u ≤ p) (hp2 : 4*u*Real.exp 2 ≤ p)
    (hb : 0 ≤ B) (hη : 1/D^2 ≤ η^3)
    (hA : A ≤ 2*Real.exp 2*p*(B/D) + p^20*η^3) (hR : D^2*R ≤ ε) :
    2*(1/D^8) + 2*u/D*A + R + (3+2*u)*(2/D^4) ≤
      p^2*B/D^2 + ε/D^2 + p^61/D*η^3 := by
  have hD : 0 < D := by linarith
  have hP : 1 ≤ p := by linarith
  have hη' : 0 ≤ η^3 := (by positivity : 0 ≤ 1/D^2).trans hη
  have h1 : 1/D^8 ≤ η^3/D := by
    refine (one_div_le_one_div_of_le (show 0 < D^3 by positivity)
      (pow_le_pow_right₀ hd (by decide))).trans ?_
    rw [show 1/D^3 = 1/D^2/D by ring]
    exact div_le_div_of_nonneg_right hη hD.le
  have h2 : 2/D^4 ≤ 2*(η^3/D) := by
    rw [show 2/D^4 = 2*(1/D^4) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (one_div_le_one_div_of_le (show 0 < D^3 by positivity)
      (pow_le_pow_right₀ hd (by decide))).trans ?_
    rw [show 1/D^3 = 1/D^2/D by ring]
    exact div_le_div_of_nonneg_right hη hD.le
  have h3 : 2*u/D*A ≤ p^2*B/D^2 + p^21/D*η^3 := by
    refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
    rw [mul_add]
    apply add_le_add
    · convert mul_le_mul_of_nonneg_right hp2 (show 0 ≤ p*B/D^2 by positivity) using 1 <;> ring
    convert mul_le_mul_of_nonneg_right hp1 (show 0 ≤ p^20/D*η^3 by positivity) using 1 <;> ring
  have h4 : R ≤ ε/D^2 := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h5 : 2+(3+2*u)*2 + p^21 ≤ p^61 := by
    have h6 : 4*p ≤ p^21 := calc
      _ ≤ p*p := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = p^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hP (by decide)
    have h7 : 4*p^21 ≤ p^61 := calc
      _ ≤ p*p^21 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = p^22 := by ring
      _ ≤ _ := pow_le_pow_right₀ hP (by decide)
    linarith only [h6,h7,hp,hp1]
  linear_combination 2*h1 + (3+2*u)*h2 + h3 + h4 + (η^3/D)*h5

/-- The uniform bound after averaging allows all three regimes to use
their own signed polynomial estimate. Paper: Successive sections,
Section 6, equations (15)–(17). -/
theorem comparison_bound {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) (u ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → ∀ B : ℝ, 0 ≤ B →
      Level.ScalarControl 4 (prefixCone v l) u (Real.exp 2 * (B/d) * (2*log d)) →
      let K := prefixCone v l
      ‖comparisonError K u‖ ≤ log d^2*B/(d:ℝ)^2 + ε/(d:ℝ)^2 +
        log d^61/d*(inverseWidth K)^3 := by
  obtain ⟨_,_,he⟩ := truncatedEstimate hm
  filter_upwards [he,width_lower hm,above_atom hm,eventually_ge_atTop 1000000,
    log_atTop.eventually_ge_atTop 64000,log_atTop.eventually_ge_atTop (Level.meanConstant 4),
    log_atTop.eventually_ge_atTop (2*|u|),log_atTop.eventually_ge_atTop (4*|u| *Real.exp 2),
    (rootError_small u).eventually (ge_mem_nhds hε),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |u|] with d he hw ha hd hp hc hu hv hr hd'
  intro l hl v h B hB hb K
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hw' := (hw l hl v h).2
  have hP : 0 < log d := by linarith
  have hδ : 0 < K.dimension := lt_of_lt_of_le (by positivity) hw'
  have ht : 0 ≤ cutoffTime K := by unfold cutoffTime;positivity
  have hsc := Level.weightedMean_scalar 4 (by norm_num; linarith) v l hd hp hw' hd' hb
  have hi := hsc.trans_eq (show Level.meanError 4 K 0 + Real.exp 2 * (B/d) * (2*log d) =
      Level.meanError 4 K B by unfold Level.meanError Level.fixedError Level.inversionError; ring)
  obtain ⟨h1,h2⟩ := Level.lower_width hδ hD
  exact (compare_rankOne u (by omega) (ha l hl v h) ht (he l hl v h).2 hi).trans
    (absorb_error hD (by linarith) (abs_nonneg u) hu hv hB (h1.trans h2)
      (Level.meanError_le 4 hδ hD (by linarith) hc) hr)

end EllipsoidFitting.CriticalCLT.PilotWidth
