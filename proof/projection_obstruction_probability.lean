import proof.radial.conditional_matrix_tail
import proof.dual
import graph.projection_obstruction
import graph.offdiag.gram.actual.mp_window
import graph.h2.covariance

/-!
# Projection obstruction probability

This module collects the following parts, each in its own section:

- `independent_moment_transfer`
- `projection_obstruction_probability`: A lower bound on the size of the projected identity in a Gaussian sample
-/

/-! ## `independent_moment_transfer` -/

section

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

/-- A nonnegative jointly measurable statistic of independent variables inherits
both integrability and a uniform bound on its section integrals. -/
theorem integrable_integral_le_of_indepFun_section
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (f : α × β → ℝ) (hf : Measurable f) (hnon : ∀z,0 ≤ f z) {C : ℝ}
    (hsecI : ∀a,Integrable (fun ω=>f (a,Y ω)) μ)
    (hsec : ∀a,(∫ω,f (a,Y ω) ∂μ) ≤ C) :
    Integrable (fun ω=>f (X ω,Y ω)) μ ∧
      (∫ω,f (X ω,Y ω) ∂μ) ≤ C := by
  have hmap : μ.map (fun ω=>(X ω,Y ω))=(μ.map X).prod (μ.map Y) :=
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hSectionMeas (a : α) : Measurable (fun y=>f (a,y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hI (a : α) : Integrable (fun y=>f (a,y)) (μ.map Y) :=
    (integrable_map_measure (hSectionMeas a).aestronglyMeasurable hY.aemeasurable).mpr (hsecI a)
  have hE (a : α) : (∫y,f (a,y) ∂μ.map Y) ≤ C := by
    rw [integral_map hY.aemeasurable (hSectionMeas a).aestronglyMeasurable]
    exact hsec a
  have hOuter : Integrable (fun a=>∫y,‖f (a,y)‖ ∂μ.map Y) (μ.map X) := by
    apply Integrable.of_bound hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
    apply Filter.Eventually.of_forall
    intro a
    rw [Real.norm_of_nonneg (integral_nonneg (fun y=>norm_nonneg (f (a,y))))]
    simpa only [Real.norm_of_nonneg (hnon _)] using hE a
  have hProduct : Integrable f ((μ.map X).prod (μ.map Y)) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hI,hOuter⟩
  have hJoint : Integrable f (μ.map (fun ω=>(X ω,Y ω))) := by rw [hmap];exact hProduct
  refine ⟨hJoint.comp_measurable (hX.prodMk hY),?_⟩
  calc
    _ = ∫z,f z ∂μ.map (fun ω=>(X ω,Y ω)) :=
      (integral_map (hX.prodMk hY).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫a,∫y,f (a,y) ∂μ.map Y ∂μ.map X := by rw [hmap,integral_prod _ hProduct]
    _ ≤ ∫_a,C ∂μ.map X := integral_mono hProduct.integral_prod_left
      (integrable_const C) hE
    _ = C := by simp

end EllipsoidFitting.Graph.RemainingScaffold.RadialCoefficientTransfer

end

/-! ## `projection_obstruction_probability` -/

section

/-! # A lower bound on the size of the projected identity in a Gaussian sample -/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Classical Matrix.Norms.L2Operator ENNReal

namespace EllipsoidFitting.Graph.ProjectedIdentityFeedback
open CompressedLiftGram

/-- At the calibrated sample sizes, a radius at most `1/(25√d)` captures the projected
identity with probability at most `5/(16d²)`. -/
theorem eventually_projection_small_ball_le :
    ∀ᶠ d : ℕ in atTop, ∀ (m : ℕ) (γ r : ℝ),
      2*((m : ℝ)/(d : ℝ)^2) = γ → 1/4 ≤ γ → γ ≤ 3/4 →
      r ≤ 1/(25 * Real.sqrt d) →
      gaussianSample d m {v | QFBound (projPerp v 1) r} ≤ ENNReal.ofReal (5/(16*(d : ℝ)^2)) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_offdiagGram_window_failure_le,
    H2Covariance.eventually_h2Gram_norm_failure_le] with d hd hG hH m γ r hcal hγ hγ1 hr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hmR : (m : ℝ) ≤ (d : ℝ)^2 := by
    have hratio : (m : ℝ)/(d : ℝ)^2 ≤ 1 := by linarith
    simpa only [one_mul] using (div_le_iff₀ (sq_pos_of_pos hdpos)).mp hratio
  have hm : m ≤ d^2 := by exact_mod_cast hmR
  let F := {v : Fin m → Fin d → ℝ | ¬QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
    (2*Real.sqrt γ*(1001/1000 : ℝ))}
  let H := {v : Fin m → Fin d → ℝ | 2 < ‖H2Covariance.h2Gram v‖}
  have hsub : {v : Fin m → Fin d → ℝ | QFBound (projPerp v 1) r} ⊆ F ∪ H := by
    intro v hv
    by_contra hout
    have hF : v ∉ F := fun h => hout (Or.inl h)
    have hH2 : v ∉ H := fun h => hout (Or.inr h)
    have hwindow : QFBound (offdiagGram v-(1+γ) • (1 : Mat m))
        (2*Real.sqrt γ*(1001/1000 : ℝ)) := by simpa [F] using hF
    have hcov : ‖H2Covariance.h2Gram v‖ ≤ 2 := by simpa [H] using hH2
    have hf := projection_radius_floor hd hm v hγ hγ1 hwindow hcov
      (by positivity : (0 : ℝ) ≤ 1/(25*Real.sqrt d)) (hv.mono hr)
    rw [div_pow, mul_pow, Real.sq_sqrt hdpos.le] at hf
    field_simp [hdpos.ne'] at hf
    linarith
  calc
    _ ≤ gaussianSample d m F + gaussianSample d m H :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (1/(4*(d : ℝ)^2)) + ENNReal.ofReal (1/(16*(d : ℝ)^2)) :=
      add_le_add (hG m γ hcal hγ hγ1) (hH m γ hcal (by linarith) hγ1)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem projection_small_ball_bound_tendsto :
    Tendsto (fun d : ℕ => ENNReal.ofReal (5/(16*(d : ℝ)^2))) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (d : ℝ)^(-(2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun d : ℕ => 5/(16*(d : ℝ)^2)) atTop (𝓝 0) := by
    have hh := h.const_mul (5/16 : ℝ)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards with d
    rw [Real.rpow_neg (Nat.cast_nonneg d), Real.rpow_ofNat]
    ring
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

private theorem one_le_projection_probability_add_failure {d m : ℕ} (r : ℝ) :
    1 ≤ gaussianSample d m {v | QFBound (projPerp v 1) r} +
      gaussianSample d m {v | ¬QFBound (projPerp v 1) r} := by
  let F := {v : Fin m → Fin d → ℝ | QFBound (projPerp v 1) r}
  change 1 ≤ gaussianSample d m F + gaussianSample d m Fᶜ
  calc
    1 = gaussianSample d m (F ∪ Fᶜ) := by simp
    _ ≤ _ := measure_union_le _ _

/-- A radius of smaller order than `d^(-1/2)` fails for the actual projected identity
with probability tending to one throughout the aspect-ratio window. -/
theorem projection_failure_tendsto_one_of_isLittleO (m : ℕ → ℕ) (r : ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, aspect d (m d) ∈ Set.Icc (1/4 : ℝ) (3/4))
    (hr : r =o[atTop] (fun d : ℕ => 1/Real.sqrt d)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (projPerp v 1) (r d)}) atTop (𝓝 1) := by
  let p := fun d => gaussianSample d (m d) {v | QFBound (projPerp v 1) (r d)}
  have hprob : ∀ᶠ d in atTop, p d ≤ ENNReal.ofReal (5/(16*(d : ℝ)^2)) := by
    filter_upwards [eventually_projection_small_ball_le, hm,
      hr.bound (by norm_num : (0 : ℝ) < 1/25)] with d hp hγ hrad
    apply hp (m d) (aspect d (m d)) (r d) (by unfold aspect; ring) hγ.1 hγ.2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hrad
    exact (le_abs_self _).trans (hrad.trans_eq (by ring))
  have hp : Tendsto p atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds projection_small_ball_bound_tendsto
      (Eventually.of_forall fun _ => zero_le) hprob
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hp (Or.inl ENNReal.one_ne_top)
  simp only [tsub_zero] at hsub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds _
    (Eventually.of_forall fun _ => prob_le_one)
  apply Eventually.of_forall
  intro d
  exact tsub_le_iff_left.mpr (one_le_projection_probability_add_failure (r d))

/-- Every radius covering the projected identity with probability tending to one
eventually exceeds a fixed multiple of the inverse square root of the dimension. -/
theorem eventually_projection_radius_gt (m : ℕ → ℕ) (r : ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, aspect d (m d) ∈ Set.Icc (1/4 : ℝ) (3/4))
    (hf : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (projPerp v 1) (r d)})
      atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, 1/(25*Real.sqrt d) < r d := by
  have hq : (0 : ℝ≥0∞) < 1/4 := by norm_num
  filter_upwards [eventually_projection_small_ball_le, hm, hf.eventually_lt_const hq,
    projection_small_ball_bound_tendsto.eventually_lt_const hq] with d hs hγ hfail hbudget
  by_contra! hr
  have hball := hs (m d) (aspect d (m d)) (r d) (by unfold aspect; ring) hγ.1 hγ.2 hr
  have hsum := (one_le_projection_probability_add_failure (d := d) (m := m d) (r d)).trans
    (add_le_add (hball.trans hbudget.le) hfail.le)
  have hreal := ENNReal.toReal_mono (by finiteness) hsum
  norm_num [ENNReal.toReal_add, ENNReal.toReal_div] at hreal

/-- A dual certificate requiring an operator gap `r = o(slack)` and vanishing
failure must have `d^(-1/2) = o(slack)`. -/
theorem inverse_sqrt_isLittleO_of_projection_gap (m : ℕ → ℕ) (r slack : ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, aspect d (m d) ∈ Set.Icc (1/4 : ℝ) (3/4))
    (hf : Tendsto (fun d => gaussianSample d (m d) {v | ¬QFBound (projPerp v 1) (r d)})
      atTop (𝓝 0))
    (hr : r =o[atTop] slack) :
    (fun d : ℕ => 1/Real.sqrt d) =o[atTop] slack := by
  apply IsBigO.trans_isLittleO (g := r) _ hr
  apply IsBigO.of_bound 25
  filter_upwards [eventually_projection_radius_gt m r hm hf] with d hd
  have hpos : 0 ≤ 1/(25*Real.sqrt (d : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hpos.trans hd.le)]
  calc
    1 / Real.sqrt (d : ℝ) = 25 * (1 / (25 * Real.sqrt (d : ℝ))) := by ring
    _ ≤ 25 * r d := by gcongr


end EllipsoidFitting.Graph.ProjectedIdentityFeedback

namespace EllipsoidFitting.Graph.RemainingScaffold

/-- The operator-gap field in every calibrated dual certificate forces its slack
to dominate `d^(-1/2)` strictly in asymptotic order. -/
theorem CalibratedDualBounds.inverse_sqrt_isLittleO_slack {ε : ℝ} {slack margin : ℕ → ℝ}
    {P : Quantitative.CalibratedWitness ε slack margin} (B : CalibratedDualBounds P) :
    (fun d : ℕ => 1/Real.sqrt d) =o[atTop] slack := by
  apply ProjectedIdentityFeedback.inverse_sqrt_isLittleO_of_projection_gap
    P.samplePlus B.gapRadius slack _ B.gap B.gap_small
  filter_upwards [P.eventually_scalar_parameters] with d hd
  exact ⟨(by norm_num : (1/4 : ℝ) ≤ 1/2).trans hd.2.2.1.1.le, hd.2.2.1.2⟩

/-- In sample counts, the calibrated dual certificate requires a window growing
faster than the dimension to the power `3/2`. -/
theorem CalibratedDualBounds.dimension_three_halves_isLittleO_sampleSlack {ε : ℝ}
    {slack margin : ℕ → ℝ} {P : Quantitative.CalibratedWitness ε slack margin}
    (B : CalibratedDualBounds P) :
    (fun d : ℕ => (d : ℝ)^(3/2 : ℝ)) =o[atTop] (fun d : ℕ => (d : ℝ)^2 * slack d) := by
  have h := B.inverse_sqrt_isLittleO_slack.mul_isBigO
    (isBigO_refl (fun d : ℕ => (d : ℝ)^2) atTop)
  apply h.congr' _ (Eventually.of_forall fun d => mul_comm _ _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  change (1/Real.sqrt (d : ℝ)) * (d : ℝ)^2 = (d : ℝ)^(3/2 : ℝ)
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hdpos.le,
    ← Real.rpow_two, ← Real.rpow_add hdpos]
  norm_num

end EllipsoidFitting.Graph.RemainingScaffold

end
