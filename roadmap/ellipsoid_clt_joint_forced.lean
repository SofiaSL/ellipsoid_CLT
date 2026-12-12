import roadmap.ellipsoid_clt_level_shift_simultaneous

/-!
# Joint control of pilot projections using a single relaxed cone

The two differently constrained projections have a sum obeying the same
operator cap and the same approximate equations. Testing its normalized
direction suffices, without a net over the intermediate levels.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open TighterWindow Spectral GOE.Mixed PilotWidth
variable {d j m : ℕ} {a b : ℝ}

open Offset
open private Offset.width_quantile Offset.unlikely_section Offset.margin Offset.absorb
  from roadmap.ellipsoid_clt_offset_forced
open private Offset.unit_row Offset.prefix_measure from roadmap.ellipsoid_clt_offset_diameter
open private Separator.conditional_markov from roadmap.ellipsoid_clt_separator_probe
open private PilotWidth.op_cap from roadmap.ellipsoid_clt_row_shift

def Feasible (v : Offset.Cloud d m) (j : ℕ) (X : Mat d) :=
  NearPilot v j X ∧ ((10*X.trace) • (1:Mat d) - (d:ℝ) • X).PosSemidef

theorem capped (hd : 0 < d) {v : Offset.Cloud d m} {x : MatE d}
    (hx : Feasible v j (toMat x)) (hn : ‖x‖ = 1) : CappedUnit x :=
  capped_unit (v:=v) (j:=0) hd ⟨hx.1.1,hx.2,fun _ hi => by omega⟩ hn

def Breach (j m : ℕ) (P : Set (MatE d × MatE d)) :=
  {z : Offset.Cloud d m × MatE d | ∃ x, ‖x‖ = 1 ∧ Feasible z.1 j (toMat x) ∧ (z.2,x) ∈ P}

theorem breach_meas (j m : ℕ) {P : Set (MatE d × MatE d)} (hp : IsClosed P) :
    MeasurableSet (Breach j m P) := by
  let S := {z : (Offset.Cloud d m × MatE d) × MatE d |
    ‖z.2‖ = 1 ∧ Feasible z.1.1 j (toMat z.2) ∧ (z.1.2,z.2) ∈ P}
  have ht := continuous_toMat (d:=d)
  have hs : IsClosed S := by
    simp only [S,Feasible,NearPilot,ofPred_and,ofPred_forall]
    refine (isClosed_eq continuous_snd.norm continuous_const).inter
      (((IsClosed.inter (isClosed_setOfPred_posSemidef.preimage (ht.comp continuous_snd))
        (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ (by fun_prop))).inter
          (isClosed_setOfPred_posSemidef.preimage (by fun_prop))).inter (hp.preimage (by fun_prop)))
    simp only [rankOne_evaluation]
    fun_prop
  have he : Breach j m P = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨x,h⟩
      exact ⟨(z,x),h,rfl⟩
    · rintro ⟨⟨y,x⟩,h,rfl⟩; exact ⟨x,h⟩
  rw [he]
  obtain ⟨C,hC,e⟩ := (isSigmaCompact_univ.of_isClosed_subset hs (subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hC n).measurableSet

theorem relaxed :
    ∀ᶠ d : ℕ in atTop, ∀ (j m : ℕ), j ≤ m →
    (d:ℝ)^2 / log (d:ℝ)^200 ≤ j → (j:ℝ) ≤ (d:ℝ)^2 →
    ∀ P E : Set (MatE d × MatE d), IsClosed P → MeasurableSet E →
    (GaussianPath.pairLaw (MatE d)).real E ≤ 200*exp (-((d:ℝ)/12500)) →
    (∀ (g y : MatE d), (g,y) ∉ E → ∀ x, CappedUnit x → (g,x) ∈ P →
      ⟪y,x⟫ ≤ √j - d / log (d:ℝ)^1100) →
    (pilotLawMeasure d m).real
      {v | exp (-((d:ℝ)/50000)) ≤ (stdGaussian (MatE d)).real (Prod.mk v ⁻¹' Breach j m P)} ≤
        exp (-((d:ℝ)/50000)) := by
  filter_upwards [escape,Offset.margin,Offset.absorb,eventually_gt_atTop (0:ℕ)] with d he hr hb hd
  intro j m hj hlo hhi P E hP hE htail h
  let μ := stdGaussian (MatE d)
  let A := {g | μ.real (Prod.mk g ⁻¹' E) < 1/2}
  have hm : MeasurableSet A := measurableSet_lt
    (measurable_measure_prodMk_left hE).ennreal_toReal measurable_const
  have hu : μ.real Aᶜ ≤ 2*(200*exp (-((d:ℝ)/12500))) := by
    have hh : Aᶜ = {g | 1/2 ≤ μ.real (Prod.mk g ⁻¹' E)} := by ext; simp [A]
    rw [hh]
    exact (Offset.unlikely_section hE).trans (mul_le_mul_of_nonneg_left htail (by norm_num))
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-((d:ℝ)/50000)))
  refine (Separator.conditional_markov (pilotLawMeasure d m) μ (breach_meas j m hP)
    hm (show 0 ≤ 3*exp (-(d:ℝ)/16) by positivity) ?_ _).trans
    ((add_le_add hu le_rfl).trans hb)
  intro g hg
  let S := {x | CappedUnit x ∧ (g,x) ∈ P}
  by_cases hs : S.Nonempty
  · have hw := Offset.width_quantile hs (fun _ hx => hx.1.1) hg
      (fun y hy x hx => h g y hy x hx.1 hx.2)
    have hwidth : (∫ y, directionSupport S y ∂μ) ≤ √j - d / log (d:ℝ)^1101 := by
      unfold μ; linarith only [hw,hr]
    have hv := he j hlo hhi S (fun x hx => ⟨hx.1.1,hx.1.2.1.isHermitian,hx.1.2.2⟩) hwidth
    refine le_trans ?_ ((Offset.prefix_measure hj _).trans hv)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro v ⟨x,hx,hc,hg⟩
    refine ⟨x,⟨capped hd hc hx,hg⟩,fun i => ?_⟩
    exact Offset.unit_row hd hc.1 (by rwa [ofMat_toMat]) (Fin.castLE hj i) i.isLt
  · have ht : (fun v : Offset.Cloud d m => (v,g)) ⁻¹' Breach j m P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨x,hx,hc,hg⟩
      exact hs ⟨x,capped hd hc hx,hg⟩
    rw [ht,measureReal_empty];positivity

end EllipsoidFitting.CriticalCLT.Level.Joint
