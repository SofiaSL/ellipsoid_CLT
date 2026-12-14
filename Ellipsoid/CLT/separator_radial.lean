import Ellipsoid.CLT.separator_dual

/-! # Radial truncation in the separating functional -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal NNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow

variable {d m : ℕ}

private lemma radial_fourth (hd : 0 < d) :
    Integrable (fun g => radial g ^ 4) (stdGaussianPoint d) ∧
    (∫ g, radial g ^ 4 ∂stdGaussianPoint d) ≤ 60 := by
  simp_rw [radial_eq, div_pow]
  refine ⟨(integrable_chiSq_sub_pow d 4).div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity)]
  rw [show (√d)^4 = (d:ℝ)^2 by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]]
  exact integral_chiSq_sub_fourth d

private lemma excess_moments (hd : 0 < d) {B : ℝ} (hB : 0 < B) :
    let F (g : Fin d → ℝ) := largeRadius B g ^ 2
    MemLp F 2 (stdGaussianPoint d) ∧
      (∫ g, F g ∂stdGaussianPoint d) ≤ 60 / B^2 ∧
      Var[F; stdGaussianPoint d] ≤ 60 := by
  intro F
  have hpt (g : Fin d → ℝ) : F g ^ 2 ≤ radial g ^ 4 ∧ F g ≤ radial g ^ 4 / B^2 := by
    unfold F largeRadius
    split
    next h =>
      refine ⟨by ring_nf; exact le_rfl, ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have hu : B^2 ≤ radial g^2 := by simpa using pow_le_pow_left₀ hB.le h.le 2
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (radial g))]
    next => norm_num; constructor <;> positivity
  have hF : Measurable F := by
    have hr : Measurable (@radial d) := by unfold radial dotProduct; fun_prop
    exact (Measurable.ite (measurableSet_lt measurable_const hr.abs) hr measurable_const).pow_const 2
  obtain ⟨hi,hv⟩ := radial_fourth hd
  have h2 : MemLp F 2 (stdGaussianPoint d) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
      (hi.mono' (by fun_prop) (.of_forall fun g => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hpt g).1))
  refine ⟨h2,?_,?_⟩
  · refine (integral_mono (h2.integrable (by norm_num)) (hi.div_const _)
      (fun g => (hpt g).2)).trans ?_
    rw [integral_div]
    exact div_le_div_of_nonneg_right hv (sq_nonneg B)
  · rw [variance_eq_sub h2]
    exact (sub_le_self _ (sq_nonneg _)).trans ((integral_mono h2.integrable_sq hi
      (fun g => (hpt g).1)).trans hv)

private lemma radial_excess_bound (hd : 0 < d) (hm : (m:ℝ) ≤ (d:ℝ)^2)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (hc : 60 / B^2 ≤ ε^2 / 2) :
    stdGaussianSample d m {v | ε * d < l2 (largeRadius B ∘ v)} ≤
      ENNReal.ofReal ((240 / ε^4) / (d:ℝ)^2) := by
  let F (g : Fin d → ℝ) := largeRadius B g ^ 2
  let X (v : Fin m → Fin d → ℝ) := ∑ i, F (v i)
  let μ := stdGaussianSample d m
  obtain ⟨hF,havg,hvar⟩ := excess_moments hd hB
  have he (i : Fin m) : MeasurePreserving (fun v : Fin m → Fin d → ℝ => v i) μ
      (stdGaussianPoint d) := measurePreserving_eval _ i
  have hFi (i : Fin m) : MemLp (fun v => F (v i)) 2 μ := hF.comp_measurePreserving (he i)
  have hX : MemLp X 2 μ := memLp_finsetSum _ fun i _ => hFi i
  have hV : Var[X; μ] ≤ (d:ℝ)^2 * 60 := by
    have h := variance_sum_pi (X := fun _ : Fin m => F) (μ := fun _ => stdGaussianPoint d)
      (fun _ => hF)
    have heq : X = ∑ i : Fin m, fun v : Fin m → Fin d → ℝ => F (v i) := by
      funext v
      simp only [X, Finset.sum_apply]
    rw [heq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.le.trans (mul_le_mul hm hvar (variance_nonneg _ _) (sq_nonneg _))
  have hE : (∫ v, X v ∂μ) ≤ (d:ℝ)^2 * (ε^2 / 2) := by
    have h (i : Fin m) : (∫ v, F (v i) ∂μ) = ∫ g, F g ∂stdGaussianPoint d := by
      rw [← (he i).map_eq, integral_map (he i).measurable.aemeasurable
        (by rw [(he i).map_eq]; exact hF.aestronglyMeasurable)]
    unfold X
    rw [integral_finsetSum _ (fun i _ => (hFi i).integrable (by norm_num))]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul hm (havg.trans hc) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  let b := (d:ℝ)^2 * (ε^2 / 2)
  have hb : 0 < b := by unfold b; positivity
  refine le_trans (measure_mono ?_) ((meas_ge_le_variance_div_sq hX hb).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    have ha : (ε*d)^2 < X v := by
      have h := (Real.lt_sqrt (show 0 ≤ ε*d by positivity)).mp hv
      exact h
    change b ≤ |X v - ∫ v, X v ∂μ|
    apply le_trans _ (le_abs_self _)
    unfold b
    nlinarith
  · refine (div_le_div_of_nonneg_right hV (sq_nonneg b)).trans_eq ?_
    have hne : (d:ℝ) ≠ 0 := by positivity
    unfold b
    field_simp
    ring

/-- Every normalized strict separator satisfies the same dual bound. -/
def PairingBound (v : Fin m → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, Normalized v w → ∀ z : Fin m → ℝ, ∀ B : ℝ, 0 ≤ B →
    (∀ i, |z i| ≤ B) → ∑ i, w i * z i ≤ C * (B / strength d + l2 z / d)

private lemma inv_sq_prob (b : ℝ) :
    Tendsto (fun d : ℕ => ENNReal.ofReal (b / (d:ℝ)^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => b / (d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_pow₀ (by norm_num))
  simpa using ENNReal.tendsto_ofReal h

/-- The total absolute mass normalization suffices to replace the random nuclear norm
in the dual estimate by a constant. The result holds simultaneously for all separators. -/
theorem pairingBound_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun d => stdGaussianSample d (n d) {v | ¬ PairingBound v C}) atTop (𝓝 0) := by
  obtain ⟨D,hD,hdual⟩ := dualBound_high_probability hn
  let ε := (8*D)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  let B := 12 / ε
  have hB : 0 < B := by unfold B; positivity
  have hc : 60 / B^2 ≤ ε^2 / 2 := by
    unfold B
    field_simp
    norm_num
  refine ⟨(4*B+24)*D, by positivity, ?_⟩
  have hu := (hdual.add (inv_sq_prob 2)).add (inv_sq_prob (240/ε^4))
  rw [add_zero, add_zero] at hu
  have hlog : Tendsto (fun d : ℕ => log d / strength d) atTop (𝓝 0) := by
    refine (log_pow_div_sqrt 5).congr fun d => ?_
    rw [strength, div_div_eq_mul_div, pow_succ, mul_comm (log _) _]
  have hmax : Tendsto (fun d : ℕ => 4 * log d / √d) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero, mul_div_assoc] using (log_pow_div_sqrt 1).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_size hn, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 64,
    hmax.eventually_le_const (by norm_num : (0:ℝ)<1), hlog.eventually_le_const hε]
    with d hsize hd hl hs ha
  change 64 ≤ log d at hl
  have hm : (n d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  let μ := stdGaussianSample d (n d)
  have hsub : {v : Fin (n d) → Fin d → ℝ | ¬ PairingBound v ((4*B+24)*D)} ⊆
      ({v | ¬ DualBound v D} ∪ {v | ¬ ∀ i, |radial (v i)| ≤ log d}) ∪
        {v | ε * d < l2 (largeRadius B ∘ v)} := by
    intro v hv
    by_contra hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hbad
    have hsmall : D * (log d / strength d + l2 (largeRadius B ∘ v) / d) ≤ 1/4 := by
      have he : l2 (largeRadius B ∘ v) / d ≤ ε := (div_le_iff₀ (by positivity)).mpr hbad.2
      refine (mul_le_mul_of_nonneg_left (add_le_add ha he) hD.le).trans_eq ?_
      unfold ε
      field_simp
      ring
    apply hv
    intro w hw z M hM hz
    exact hbad.1.1.pair (by positivity)
      (bounded_nuclear hd hB.le (by linarith) hbad.1.1 hbad.1.2 hsmall hw) z hM hz
  exact (measure_mono (μ := μ) hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add le_rfl (radial_max_bound hd hl hs hm)))
      (radial_excess_bound hd hm hB hε hc)))

end EllipsoidFitting.CriticalCLT.Separator
