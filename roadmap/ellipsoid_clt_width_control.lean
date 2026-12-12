import roadmap.ellipsoid_clt_width_stop

/-!
# Uniform width control from the one-row bias and variance estimates

The reciprocal remaining sample count is summable with logarithmic loss.
This makes the probability of exiting a band of width d log(d)^70 vanish.
The band keeps the pilot statistical dimension above the polar atom cutoff.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace EllipsoidFitting.CriticalCLT
namespace PilotWidth

def band (d : ℕ) := (d:ℝ)*Real.log d ^ 70

def bias (C : ℝ) (d m l : ℕ) := C * Real.log d ^ 60 * d * (1 / ((m-l:ℕ):ℝ))

/-- The path condition is needed only at the current index. The moment
bounds quantify over all histories within the stated band.
Paper: Successive sections, equations (7) and (10). -/
def LocalMoments (m : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in atTop, ∀ l < pilotCount d (m d),
    ∀ v : Fin (m d) → Fin d → ℝ, |offset l v| ≤ band d →
      MomentBounds (prefixCone v l) (bias C d (m d) l) (C * Real.log d ^ 2)

variable {m : ℕ → ℕ} {α : ℝ}

theorem eventually_small_sample (hm : CriticalScale m α) :
    ∀ᶠ d in atTop, (m d:ℝ) ≤ (d:ℝ)^2 ∧ Real.log ((m d:ℝ)+1) ≤ 3*Real.log d := by
  filter_upwards [hm.sampleCount_div_sq.eventually_lt_const (by norm_num : (1:ℝ)/4 < 1),
    eventually_ge_atTop (2:ℕ)] with d h hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hu : (m d:ℝ) ≤ (d:ℝ)^2 := by
    simpa using ((div_lt_iff₀ (by positivity : 0 < (d:ℝ)^2)).mp h).le
  refine ⟨hu, ?_⟩
  have h3 : (m d:ℝ)+1 ≤ (d:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg (d:ℝ))]
  apply (Real.log_le_log (by positivity) h3).trans
  rw [Real.log_pow]
  norm_num

private theorem arithmetic {d p M C A y : ℝ} (hd : 1 ≤ d) (hp : 1 ≤ p) (hC : 0 < C)
    (hm : M ≤ d^2) (ha : A ≤ C*p^60*d*(2*(3*p)))
    (hy : (d*p^70)^2*y ≤ 1+2*(d*p^70)*A+M*(C*p^2)) :
    y ≤ (1+13*C)/p^9 := by
  have hd' : 0 < d := by linarith
  have hp' : 0 < p := by linarith
  have h0 : 1 ≤ d^2*p^131 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) (one_le_pow₀ hp)
  have h1 : M*(C*p^2) ≤ C*d^2*p^131 := by
    rw [mul_assoc C, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hm (pow_le_pow_right₀ hp (by norm_num))
      (sq_nonneg _) (sq_nonneg _)) hC.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d*p^70)^2)
  apply hy.trans
  rw [show (d*p^70)^2*((1+13*C)/p^9) = (1+13*C)*d^2*p^131 by field_simp]
  linarith only [h0,h1,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(d*p^70))]

theorem log_atTop : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Probability of an early stop vanishes, including for the singular
one-row envelope inversely proportional to the remaining row count.
Paper: Successive sections, Section 5. -/
theorem width_control (hm : CriticalScale m α) (h : LocalMoments m) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | stop offset (pilotCount d (m d)) (band d) v < pilotCount d (m d)}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hrow⟩ := h
  have ht : Tendsto (fun d : ℕ => (1+13*C)/(Real.log d)^9) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (9:ℕ) ≠ 0)).comp log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_small_sample hm, hrow, prefixCone_initial_bound,
    eventually_ge_atTop (1:ℕ), log_atTop.eventually_ge_atTop 1] with d hm' hr h0 hd hp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : 0 < Real.log d := by linarith
  let j := pilotCount d (m d)
  have hj : j ≤ m d := Nat.sub_le _ _
  have h₀ (v : Fin (m d) → Fin d → ℝ) : |offset 0 v| ≤ 1 := by
    simpa [offset] using h0 v
  have hbound := stop_bound hd j hj (band d) (by unfold band; positivity)
    (bias C d (m d)) (fun _ => C*Real.log d^2) h₀
    (fun l _ => by unfold bias; positivity) (fun _ _ => by positivity) hr
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  apply arithmetic hd' hp hC ((Nat.cast_le.mpr hj).trans hm'.1) _ hbound
  unfold bias
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((remaining_sum j _ hj).trans
    (mul_le_mul_of_nonneg_left hm'.2 (by norm_num))) (by positivity)

open RowVariation

set_option maxRecDepth 4096 in
private theorem band_large (p D : ℝ) (n : ℕ) (hn : 71 ≤ n) (hp : 100 ≤ p) (hd : 1 ≤ D) :
    3 * (D*p^70) < (⌊D*p^n⌋₊:ℝ)+1 ∧ 1 + (5/2 + 2*Real.pi^2*p) ≤ D*p^70 := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  constructor
  · have h : 3*p^70 ≤ p^n := calc
      _ ≤ p*p^70 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = p^71 := (pow_succ' p 70).symm
      _ ≤ _ := pow_le_pow_right₀ hp1 hn
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ D)).trans_lt (Nat.lt_floor_add_one _)
  · apply le_trans _ (le_mul_of_one_le_left (pow_nonneg hp0 70) hd)
    apply le_trans _ (pow_le_pow_right₀ hp1 (by decide : 2 ≤ 70))
    have hpi : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hpi hp0]

private theorem atom_arithmetic {D M B L R H T : ℝ} (h : M-H ≤ B)
    (h1 : 3*B < R+1) (h2 : 1+T ≤ B) (h4 : L+R ≤ M)
    (h5 : -B ≤ D - (H-L)) : T ≤ D := by
  linarith

set_option maxRecDepth 4096 in
/-- Before stopping the pilot remains well above the polar mass threshold. -/
theorem above_atom (hm : CriticalScale m α) :
    ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → atomThreshold d ≤ (prefixCone v l).dimension := by
  filter_upwards [log_atTop.eventually_ge_atTop 100, eventually_ge_atTop (1:ℕ),
    hm.haar_slack.eventually_const_lt (show α+kappa-1 < α+kappa by linarith),
    ((tendsto_pow_atTop (by decide : (70:ℕ) ≠ 0)).comp log_atTop).eventually_ge_atTop
      (1-(α+kappa))] with d hp hd hα hband
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := (lt_div_iff₀ (by linarith : (0:ℝ) < d)).mp hα
  change 1-(α+kappa) ≤ Real.log d^70 at hband
  have hbound : (m d:ℝ) - haarCenter d ≤ band d := by
    unfold band
    linarith only [hh,mul_le_mul_of_nonneg_right hband (Nat.cast_nonneg d)]
  have h : 3*band d < (lastBlockSize d:ℝ)+1 ∧ 1+atomThreshold d ≤ band d :=
    band_large _ _ 1000 (by decide) hp hd'
  intro l hl v hv
  have h4 : (l:ℝ) + lastBlockSize d ≤ (m d:ℝ) := by
    unfold pilotCount at hl
    exact_mod_cast (show l + lastBlockSize d ≤ m d by omega)
  exact atom_arithmetic hbound h.1 h.2 h4 (abs_le.mp hv).1

/-- Comparison estimates may deteriorate near the last index. Only their
sum must vanish, and the dimension band is required at the tested prefix. -/
def BandedComparison (m : ℕ → ℕ) : Prop :=
  ∀ u : ℝ, ∃ b : ℕ → ℕ → ℝ,
    Tendsto (fun d => ∑ l ∈ Finset.range (pilotCount d (m d)), b d l) atTop (𝓝 0) ∧
    ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), 0 ≤ b d l ∧
      ∀ v : Fin (m d) → Fin d → ℝ, |offset l v| ≤ band d →
        ‖comparisonError (prefixCone v l) u‖ ≤ b d l

theorem pilotStep_of_band (hm : CriticalScale m α) (hw : LocalMoments m)
    (h : BandedComparison m) : PilotStepEstimate m := by
  apply pilotStepEstimate_of_comparison hm
  intro u
  obtain ⟨b,hs,hb⟩ := h u
  refine ⟨fun d => stop offset (pilotCount d (m d)) (band d), b,
    fun _ => measurable_stop _ _ _ offset_measurable, width_control hm hw, hs, ?_⟩
  filter_upwards [hb,above_atom hm] with d hd ha
  intro i hi
  refine ⟨fun v g => alive_update _ _ v i g, (hd _ hi).1, fun v hv => ?_⟩
  have he := ((alive _ _ _ _ _).mp hv).2 _ le_rfl
  exact ⟨ha _ hi v he, (hd _ hi).2 v he⟩

end PilotWidth
end EllipsoidFitting.CriticalCLT
