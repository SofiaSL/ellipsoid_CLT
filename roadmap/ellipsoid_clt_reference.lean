import roadmap.ellipsoid_clt_residual_sample
import roadmap.ellipsoid_clt_section_characteristic
import roadmap.ellipsoid_clt_separator_budget

/-!
# An independent reference matrix for the final block

Projecting the identity detects every nonzero PSD cone. The directional
derivatives of the energy make this a measurable function of the earlier
rows. Normalizing then gives a reference test for the residual estimate.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Matrix Filter Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.SupportAlignment

open private lt_prefixEnergy_iff isClosed_prefixSection from roadmap.ellipsoid_clt_pilot

variable {d m : ℕ}

theorem measurable_energy (l : ℕ) (H : Mat d) :
    Measurable (fun v : Fin m → Fin d → ℝ => prefixEnergy v l H) := by
  apply measurable_of_Ioi
  intro b
  let C := fun q : ℚ => {p : (Fin m → Fin d → ℝ) × Mat d | InSectionCone p.1 l p.2 ∧
    (q:ℝ) ≤ 2*frobInner H p.2 - frobInner p.2 p.2}
  have hc (q : ℚ) : IsClosed (C q) := by
    unfold C
    simp only [Set.ofPred_and]
    exact (isClosed_prefixSection _ _ _).inter (isClosed_le continuous_const (by unfold frobInner; fun_prop))
  have he : {v : Fin m → Fin d → ℝ | b < prefixEnergy v l H} =
      ⋃ q : {q : ℚ // b < (q:ℝ)}, Prod.fst '' C q := by
    ext v
    rw [Set.mem_ofPred, lt_prefixEnergy_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨X,hX,hb⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hb
      exact ⟨⟨q,hq⟩,(v,X),⟨hX,hq'.le⟩,rfl⟩
    · rintro ⟨q,⟨v,X⟩,⟨hX,hq⟩,rfl⟩
      exact ⟨X,hX,q.property.trans_le hq⟩
  change MeasurableSet {v : Fin m → Fin d → ℝ | b < prefixEnergy v l H}
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  obtain ⟨K,hK,e⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset (hc q) (Set.subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

private lemma measurable_pair (l : ℕ) (H B : Mat d) :
    Measurable (fun v : Fin m → Fin d → ℝ => 2 * frobInner B (prefixProjection v l H)) := by
  let f := fun (t : ℝ) (v : Fin m → Fin d → ℝ) => t⁻¹ •
    (prefixEnergy v l (H + t • B) - prefixEnergy v l H)
  refine measurable_of_tendsto_metrizable' (f := f) (𝓝[>] (0 : ℝ)) (fun t => ?_)
    (tendsto_pi_nhds.mpr fun v => ?_)
  · exact (measurable_const (a := t⁻¹)).smul
      ((measurable_energy l _).sub (measurable_energy l _))
  · simpa only [f, zero_add, zero_smul, add_zero] using
      (prefixEnergy_line_deriv v l H B 0).tendsto_slope_zero_right

theorem measurable_projection (l : ℕ) (H : Mat d) :
    Measurable (fun v : Fin m → Fin d → ℝ => prefixProjection v l H) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have h := (measurable_pair (m := m) l H (Matrix.single i j 1)).div_const 2
  simpa [frobInner_eq_sum,Matrix.single_apply, ite_and] using h

private lemma proj_value {v w : Fin m → Fin d → ℝ} {l : ℕ}
    (h : ∀ i : Fin m, i.val < l → v i = w i) (H : Mat d) :
    prefixEnergy v l H = prefixEnergy w l H := by
  have he (X : Mat d) : InSectionCone v l X ↔ InSectionCone w l X := by
    unfold InSectionCone
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => by rw [h i hi]
  simp_rw [prefixEnergy, he]

theorem projection_congr {v w : Fin m → Fin d → ℝ} {l : ℕ}
    (h : ∀ i : Fin m, i.val < l → v i = w i) (H : Mat d) :
    prefixProjection v l H = prefixProjection w l H := by
  ext i j
  let B := Matrix.single i j (1:ℝ)
  have hl := prefixEnergy_line_deriv v l H B 0
  simp_rw [proj_value h] at hl
  have he := hl.unique (prefixEnergy_line_deriv w l H B 0)
  simpa [B,frobInner_eq_sum,Matrix.single_apply, ite_and] using he

open private PilotProjection.inner_eq_frob from roadmap.ellipsoid_clt_energy_gradient
open private RowVariation.split_prefix RowVariation.coords RowVariation.cone
  RowVariation.proj from roadmap.ellipsoid_clt_row_variation

private lemma identity_detects (v : Fin m → Fin d → ℝ) (l : ℕ)
    (hz : prefixProjection v l 1 = 0) (H : Mat d) : prefixEnergy v l H = 0 := by
  have h := (RowVariation.split_prefix v l 1).choose_spec.2.2
    (RowVariation.coords (prefixProjection v l H)) (prefixProjection_mem v l H)
  rw [inner_sub_left, PilotProjection.inner_eq_frob, PilotProjection.inner_eq_frob] at h
  change frobInner 1 (prefixProjection v l H) -
    frobInner (prefixProjection v l 1) (prefixProjection v l H) ≤ 0 at h
  rw [hz, frobInner_one_left] at h
  have hp := (prefixProjection_mem v l H).1
  have ht : (prefixProjection v l H).trace ≤ 0 := by simpa [frobInner] using h
  rw [prefixEnergy_eq_projection, hp.trace_eq_zero_iff.mp (le_antisymm ht hp.trace_nonneg)]
  simp [frobInner]

/-- Canonical reference for a pilot of nonzero width. -/
def reference (v : Fin m → Fin d → ℝ) :=
  (√(prefixEnergy v (pilotCount d m) 1))⁻¹ • prefixProjection v (pilotCount d m) 1

theorem measurable_reference (m d : ℕ) : Measurable (reference (m := m) (d := d)) :=
  (measurable_energy _ _).sqrt.inv.smul (measurable_projection _ _)

theorem reference_congr {v w : Fin m → Fin d → ℝ}
    (h : ∀ i : Fin m, i.val < pilotCount d m → v i = w i) :
    reference v = reference w := by
  rw [reference, reference, proj_value h, projection_congr h]

open TighterWindow

theorem reference_mem (v : Fin m → Fin d → ℝ) :
    InSectionCone v (pilotCount d m) (reference v) := by
  let K := prefixCone v (pilotCount d m)
  let a := (√(prefixEnergy v (pilotCount d m) 1))⁻¹
  let X := prefixProjection v (pilotCount d m) 1
  have h : ofMat X ∈ K := by
    rw [mem_prefixCone, toMat_ofMat]
    exact prefixProjection_mem _ _ _
  have h' := K.smul_mem (ofMat X) h a (by positivity : 0 ≤ a)
  change InSectionCone _ _ (toMat (a • ofMat X)) at h'
  exact h'

theorem reference_cap {v : Fin m → Fin d → ℝ} (hv : 0 < pilotDimension v) :
    UnitCap (reference v) := by
  let l := pilotCount d m
  let X := prefixProjection v l 1
  have hn : X ≠ 0 := by
    intro h
    have h₀ (H : Mat d) : pilotEnergy v H = 0 := identity_detects v l h H
    simp only [pilotDimension,h₀,integral_zero,lt_self_iff_false] at hv
  have hp : 0 < frobInner X X := by
    rw [← norm_sq_ofMat]
    apply sq_pos_of_ne_zero
    apply norm_ne_zero_iff.mpr
    intro he
    exact hn (by simpa using congrArg toMat he)
  refine ⟨(reference_mem v).1, (reference_mem v).2.1, ?_⟩
  rw [reference,prefixEnergy_eq_projection, frobInner_smul_left,
    frobInner_comm _ (_ • _), frobInner_smul_left]
  change (√(frobInner X X))⁻¹ * ((√(frobInner X X))⁻¹ * frobInner X X) = 1
  rw [← mul_assoc, ← sq, inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

end EllipsoidFitting.CriticalCLT.SupportAlignment
