import roadmap.ellipsoid_clt_level_free_trace

/-!
# Common probe estimates for the uncapped substitution

Retain the capped length alongside the free one. Their joint control
makes the uncapped direction a small perturbation of a capped witness.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral GOE GOE.Mixed
open PilotWidth (inverseWidth probeRadius cutoffTime)
open private GOE.Mixed.scaled_bound from roadmap.ellipsoid_clt_mixed_geometry
variable {d m j : ℕ} {a r : ℝ} {v : Fin m → Fin d → ℝ} {K C : SectionCone (MatE d)}
  {g : MatE d}

theorem event (C : SectionCone (MatE d)) (hd : 100 ≤ d) (hl : 10^20 ≤ log d)
    (ht : (d:ℝ)^2*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18)
    {A B : Set (MatE d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : (stdGaussian (MatE d)).real A ≤ exp (-((d:ℝ)/50000)))
    (hb : (stdGaussian (MatE d)).real B ≤ 20/(d:ℝ)^40) :
    ∃ E : Set (MatE d), MeasurableSet E ∧ (stdGaussian (MatE d)).real Eᶜ ≤ 1/(d:ℝ)^18 ∧
      ∀ g ∈ E, g ∉ A ∧ g ∉ B ∧ g ∈ Good d ∧ |‖C.proj g‖-√C.dimension| ≤ log d+10 := by
  have hd' : 100 ≤ (d:ℝ) := by exact_mod_cast hd
  have h1 : 1 ≤ (d:ℝ) := by linarith
  have h2 : 0 < (d:ℝ) := by positivity
  let F := {x | log d + 10 ≤ |‖C.proj x‖-√C.dimension|}
  have hF : MeasurableSet F := measurableSet_le measurable_const
    ((C.continuous_proj.norm.sub continuous_const).abs.measurable)
  have hf : (stdGaussian (MatE d)).real F ≤ 2/(d:ℝ)^40 := by
    apply (C.projection_length_tail (PilotWidth.Shift.log_nonneg d)).trans
    rw [div_eq_mul_one_div (2:ℝ) ((d:ℝ)^40)]
    exact mul_le_mul_of_nonneg_left (PilotWidth.Late.log_tail h2 (by linarith only [hl])) (by norm_num)
  refine ⟨((A ∪ B) ∪ ((Good d)ᶜ ∪ F))ᶜ,
    ((hA.union hB).union ((good_meas _).compl.union hF)).compl,?_,?_⟩
  · rw [compl_compl]
    apply (measureReal_union_le _ _).trans
    apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add ha hb))
      ((measureReal_union_le _ _).trans (add_le_add (good_tail (by omega)) hf))).trans
    have he : 14*exp (-((d:ℝ)/50000)) ≤ 1/(d:ℝ)^18 :=
      (mul_le_mul_of_nonneg_right (by nlinarith : 14 ≤ (d:ℝ)^2) (by positivity)).trans ht
    have h3 : exp (-((d:ℝ)/12500)) ≤ exp (-((d:ℝ)/50000)) := exp_le_exp.mpr (by linarith)
    have h4 : 44/(d:ℝ)^40 ≤ 1/(d:ℝ)^18 := by
      field_simp
      linarith [le_self_pow₀ h1 (by decide : (22:ℕ) ≠ 0)]
    simp only [div_eq_mul_inv] at h4 he h3 ⊢
    linarith only [h4,he,h3]
  intro g hg
  exact ⟨fun h => hg (.inl (.inl h)),fun h => hg (.inl (.inr h)),
    notMem_compl_iff.mp (fun h => hg (.inr (.inl h))),(lt_of_not_ge fun h => hg (.inr (.inr h))).le⟩

theorem Widths.probe_comparison (h : Widths (cone a v j) K r) (hd : 0 < d)
    (hc : |‖(cone a v j).proj g‖-√(cone a v j).dimension| ≤ log d+10)
    (hk : |‖K.proj g‖-√K.dimension| ≤ log d+10) :
    let C := cone a v j
    Comparison (scaled (unitProj K g)) (scaled (unitProj C g)) 1 (log d^36 * inverseWidth K) ∧
    ‖scaled (unitProj C g)‖ ≤ 10 := by
  intro C
  have hn := h.unshifted hc hk
  have hu := unitProj_norm C g (by rw [C.energy_eq];exact (pow_pos (h.capped_pos hc) 2).ne')
  exact ⟨compare_scaled (unitProj_norm K g (by rw [K.energy_eq];exact (pow_pos hn.1 2).ne')) hu hn.2,
    GOE.Mixed.scaled_bound hd (Offset.capped_unit hd
      ((mem_prefixCone (history a v) j _).mp (unitProj_mem C g)) hu)⟩

theorem Widths.time (h : Widths C K r) (hg : |‖K.proj g‖-√K.dimension| ≤ log d+10)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (cutoffTime K)) :
    t*probeRadius K g ≤ log d^2 := by
  have hD := h.reg.pos
  have hK := h.dpos
  have hw := PilotWidth.Late.width_lower h.reg.dim h.reg.large h.wide.width
  have hb : probeRadius K g ≤ 2*(√K.dimension/d) := by
    unfold probeRadius
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hg).2]) hD.le
  refine (mul_le_mul ht.2 hb (by unfold probeRadius;positivity)
    (by have := h.reg.log0;unfold cutoffTime;positivity)).trans ?_
  unfold cutoffTime
  rw [show log d/(√K.dimension/d) * (2*(√K.dimension/d)) = 2*log d by field_simp]
  nlinarith only [h.reg.large]

theorem Widths.change (h : Widths C K r) :
    |K.dimension-r| ≤ 2*(d*log (d:ℝ)^70) := by
  rw [abs_le]
  constructor <;> linarith only [h.distance,h.order,(abs_le.mp h.reg.band).1,(abs_le.mp h.reg.band).2]

end EllipsoidFitting.CriticalCLT.Level.Free
