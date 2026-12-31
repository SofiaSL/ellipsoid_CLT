import Ellipsoid.CLT.joint_tail

/-! # Third moments for the stopped level-four losses

The truncated ray loss is small except when the incoming row pairs
unusually strongly with the projection of the probe. Integrating first
over this row bounds the energy on the exceptional pairs. The cost of
passing to the full cut then follows from the escape estimate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open TighterWindow
open Level.Joint (Large)
open private Spectral.testRow_tail_of Spectral.heavy_scalar from Ellipsoid.CLT.support_heavy
open private PilotWidth.energy_int PilotWidth.dim_bound from Ellipsoid.CLT.row_tail

variable {d : ℕ} (K : SectionCone (MatE d))

private def exceptional : Set (ProbePair d) :=
  {p | (log d ^ 3 / d) * ‖K.proj p.2‖ < |⟪rowVector p.1, K.proj p.2⟫|}

private lemma exceptional_meas : MeasurableSet (exceptional K) := by
  have hr := continuous_rowVector (d := d)
  have hk := K.continuous_proj
  exact measurableSet_lt (by fun_prop) (by fun_prop)

private lemma pairing_bound (h : Large d) (y : MatE d) :
    (standardPointLaw d).real
      {g | (log d ^ 3 / d) * ‖y‖ < |⟪rowVector g, y⟫|} ≤ 2 / (d:ℝ)^8 := by
  by_cases hy : y = 0
  · simp [hy]
    positivity
  have hd := h.hd
  have hl := h.pos
  have hn := norm_pos_iff.mpr hy
  let r := (d:ℝ) / (log d ^ 3 * ‖y‖)
  let R := (log d ^ 3)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hR : 0 < R := by unfold R; positivity
  have hs : 8 * R * log d^2 ≤ 1 := by
    unfold R
    field_simp
    linarith only [h.high]
  have hm : ‖(r / d) • y‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    unfold r R
    field_simp
    exact le_rfl
  have he : 2 * exp (-(log d ^ 2)) ≤ 2 / (d:ℝ)^8 := by
    rw [div_eq_mul_inv, ← Real.exp_log (by positivity : (0:ℝ) < (d:ℝ)^8), ← Real.exp_neg,
      Real.log_pow]
    gcongr
    push_cast
    nlinarith only [h.high]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((Spectral.testRow_tail_of hR (sq_nonneg _) hm
      (Spectral.heavy_scalar (by exact_mod_cast hd) hR (one_le_pow₀ h.one) hs)).trans he)
  intro g hg
  simp only [mem_ofPred_eq, Level.Joint.row_scaled, abs_mul, abs_of_pos hr]
  change log d ^ 3 / (d:ℝ) * ‖y‖ < |⟪rowVector g, y⟫| at hg
  change 1 < r * |⟪rowVector g, y⟫|
  unfold r
  field_simp at hg ⊢
  exact hg

private def exceptionalEnergy (g : Fin d → ℝ) : ℝ :=
  ∫ x, (exceptional K).indicator (fun p => K.energy p.2) (g,x) ∂stdGaussian (MatE d)

private lemma exceptional_bound (h : Large d) :
    Integrable (exceptionalEnergy K) (standardPointLaw d) ∧
      (∫ g, exceptionalEnergy K g ∂standardPointLaw d) ≤ 2 / (d:ℝ)^6 := by
  let F := (exceptional K).indicator (fun p => K.energy p.2)
  have hi : Integrable F (pairLaw d) :=
    ((PilotWidth.energy_int K).comp_snd (standardPointLaw d)).indicator (exceptional_meas K)
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ g, ∫ x, F (g,x) ∂stdGaussian (MatE d) ∂standardPointLaw d) ≤ _
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  have hb (x : MatE d) : (∫ g, F (g,x) ∂standardPointLaw d) ≤
      2 / (d:ℝ)^8 * K.energy x := by
    let A := (fun g => (g,x)) ⁻¹' exceptional K
    have hm : MeasurableSet A := (by fun_prop : Measurable (fun g : Fin d → ℝ => (g,x)))
      (exceptional_meas K)
    change (∫ g, A.indicator (fun _ => K.energy x) g ∂standardPointLaw d) ≤ _
    rw [integral_indicator_const _ hm, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (pairing_bound h (K.proj x)) (K.energy_nonneg x)
  refine (integral_mono hi.integral_prod_right ((PilotWidth.energy_int K).const_mul _) hb).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (PilotWidth.dim_bound K) (by positivity : 0 ≤ 2 / (d:ℝ)^8)).trans_eq ?_
  have := h.hd
  field_simp

private lemma drop_good {a P D y : ℝ} (hD : 0 < D) (ha : 0 < a) (hp : 0 < P) :
    P / (√a / D) * ((P ^ 3 / D) * y) ≤ P^4 + P^4 / a * y^2 := by
  have h : P / (√a / D) * ((P ^ 3 / D) * y) = P ^ 4 / a * (√a * y) := by
    field_simp
    rw [sq_sqrt ha.le, mul_comm y]
  rw [h, show P ^ 4 + P ^ 4 / a * y^2 = P ^ 4 / a * (a + y^2) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (√a - y), sq_sqrt ha.le, sq_nonneg y]

private lemma truncated_bound (h : Large d) (hK : 0 < K.dimension) (g : Fin d → ℝ) :
    loss K (cutoffTime K) g ≤ 2 * log d ^ 4 + exceptionalEnergy K g := by
  have hd := h.hd
  have hp := h.pos
  let B := (fun x => (g,x)) ⁻¹' exceptional K
  have hm : MeasurableSet B := (by fun_prop : Measurable (fun x : MatE d => (g,x)))
    (exceptional_meas K)
  have hi := PilotWidth.energy_int K
  have hj := (integrable_const (μ := stdGaussian (MatE d)) (log d ^ 4)).fun_add
    (hi.const_mul (log d^4 / K.dimension))
  have ht : 0 ≤ cutoffTime K := by unfold cutoffTime; positivity
  refine (integral_mono (Level.drop_int 4 K ht g) (hj.fun_add (hi.indicator hm)) ?_).trans_eq ?_
  swap
  · rw [integral_add hj (hi.indicator hm), integral_add (integrable_const _) (hi.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    change log d ^ 4 + log d ^ 4 / K.dimension * K.dimension + exceptionalEnergy K g = _
    rw [div_mul_cancel₀ _ hK.ne', two_mul]
  intro x
  change K.drop (cutoffTime K) x (rowVector g) ≤
    log d ^ 4 + log d ^ 4 / K.dimension * K.energy x + B.indicator K.energy x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have H := K.drop_le_full ht x (rowVector g)
    have E := K.energy_nonneg x
    linarith only [H, E, (K.cut (rowVector g)).energy_nonneg x,
      show 0 ≤ log d ^ 4 + log d ^ 4 / K.dimension * K.energy x by positivity]
  rw [indicator_of_notMem hx, add_zero, K.energy_eq]
  have hb : |⟪rowVector g, K.proj x⟫| ≤ (log d ^ 3 / d) * ‖K.proj x‖ := le_of_not_gt hx
  exact (K.drop_bounds ht x (rowVector g)).2.trans
    ((mul_le_mul_of_nonneg_left hb ht).trans (drop_good (by positivity) hK hp))


private lemma cube_bound {x a b D : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ 1 - x) (hy : 1 - x ≤ 4*a + b) (hd : 1 - x ≤ D^2) :
    |x|^3 ≤ (8*a)^3 + 2 * D^4 * b := by
  by_cases h : |x| ≤ 8*a
  · exact (pow_le_pow_left₀ (abs_nonneg _) h 3).trans
      (le_add_of_nonneg_right (by positivity))
  have h1 : |x| ≤ 1 - x := by
    rcases le_or_gt 0 x with hx'|hx'
    · rw [abs_of_nonneg hx'] at h
      linarith
    rw [abs_of_neg hx']
    linarith
  have h2 : |x| ≤ 2*b := by linarith
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (h1.trans hd) 2
  have h4 : 0 ≤ a := by linarith
  calc
    _ = (|x|^2)*|x| := by ring
    _ ≤ (D^2)^2*(2*b) := mul_le_mul h3 h2 (abs_nonneg _) (sq_nonneg _)
    _ ≤ _ := by linarith only [show 0 ≤ (8*a)^3 by positivity]

private lemma cube_est (h : Large d) (hK : 0 < K.dimension) (g : Fin d → ℝ) :
    |increment K g| ^ 3 ≤ (8 * log d ^ 4)^3 + 2 * (d:ℝ)^4 *
      (2 * exceptionalEnergy K g + boundaryCost K (cutoffTime K) g) := by
  have ht : 0 ≤ cutoffTime K := by have := h.pos; unfold cutoffTime; positivity
  obtain ⟨hz,hx,hy,hd⟩ := loss_bounds K ht g
  have he : 0 ≤ exceptionalEnergy K g :=
    integral_nonneg fun _ => indicator_nonneg (fun _ _ => K.energy_nonneg _) _
  have hb : 0 ≤ boundaryCost K (cutoffTime K) g := integral_nonneg K.energy_nonneg
  exact cube_bound (one_le_pow₀ h.one) (by positivity) (by linarith)
    (by linarith only [hy, truncated_bound K h hK g]) hd

private lemma estimate {P D : ℝ} (hp : 1000 ≤ P) (hd : 1 ≤ D) :
    (8 * P ^ 4)^3 + 2 * D^4 * (2 * (2 / D^6) + 4 / D^6) ≤ P ^ 20 := by
  have hD : 0 < D := by linarith
  have hx : 2 * D^4 * (2 * (2 / D^6) + 4 / D^6) ≤ 16 := by
    field_simp
    nlinarith
  have h1 : 1 ≤ P := by linarith
  have h2 : 1000 ≤ P^8 := hp.trans (le_self_pow₀ h1 (by decide))
  linarith only [hx,one_le_pow₀ h1 (n := 12),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ P^12 by positivity)]


private lemma increment_third (h : Large d) (hK : 0 < K.dimension)
    (ht : Level.Joint.Tail 4 K) :
    (∫ g, |increment K g| ^ 3 ∂standardPointLaw d) ≤ log d ^ 20 := by
  obtain ⟨hi,he⟩ := exceptional_bound K h
  have hj := boundaryCost_integrable K (cutoffTime K)
  have hk := ((hi.const_mul 2).fun_add hj).const_mul (2 * (d:ℝ)^4)
  have hh := (integrable_const ((8 * log d ^ 4)^3)).fun_add hk
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    hh (.of_forall (cube_est K h hK))).trans ?_
  rw [integral_add (integrable_const _) hk, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add (hi.const_mul _) hj, integral_const_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) ht) (by positivity))).trans
      (estimate h.high (by exact_mod_cast h.hd))

/-- Before the pilot exits its band, the third absolute moment of the next
dimension increment grows at most polylogarithmically. This is sufficient
for the Taylor error after dividing by d.
Paper: Companion Lemma 8.4. -/
theorem fresh_third {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d →
      (∫ g, |increment (prefixCone v l) g| ^ 3 ∂standardPointLaw d) ≤ log d ^ 20 := by
  filter_upwards [Level.Joint.large, Level.Joint.tail_est 4, width_lower hm] with d h ht hw
  intro l hl v hv
  have hδ := (hw l hl v hv).2
  have hd := h.hd
  have hp := h.pos
  exact increment_third _ h (lt_of_lt_of_le (by positivity) hδ) (ht v l hδ)

end EllipsoidFitting.CriticalCLT.PilotWidth
