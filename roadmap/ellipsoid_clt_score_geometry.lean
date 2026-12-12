import roadmap.ellipsoid_clt_score_translation
import roadmap.ellipsoid_clt_score_free

/-!
# Conic and translated support on an unrestricted fixed level
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
open PilotWidth.Shift (support_attain support_pair)
variable {d n : ℕ} {v : Cloud d n} {x q p : ℝ}

abbrev sectionAt (v : Cloud d n) (x : ℝ) := CriticalCLT.Level.free (4+x) v (pilotCount d n)

theorem section_sym (v : Cloud d n) (x : ℝ) (u) (hu : u ∈ sectionAt v x) :
    (toMat u).IsSymm :=
  isHermitian_iff_isSymm.mp ((CriticalCLT.Level.mem_free _ _ _ _).mp hu).1.isHermitian

theorem section_unit {X : Mat d} (h : InPilotSlice v x X) :
    unit X ∈ coneDirections (sectionAt v x) := by
  refine ⟨(sectionAt v x).smul_mem (ofMat X) ?_ _ (by positivity), (norm_unit h.2.1).le⟩
  change ofMat X ∈ sectionAt v x
  rw [sectionAt,CriticalCLT.Level.mem_free,toMat_ofMat,h.2.1,mul_one]
  exact ⟨h.1,h.2.2⟩

theorem unit_translated {u : MatE d} (hu : u ∈ sectionAt v x) (hn : ‖u‖ = 1) :
    u - base v ∈ translated v x := by
  obtain ⟨hp,he⟩ := (CriticalCLT.Level.mem_free _ _ _ _).mp hu
  have hu' : toMat u ≠ 0 := by
    intro h0
    rw [← ofMat_toMat u,h0] at hn
    change ‖(0:MatE d)‖ = 1 at hn
    simp at hn
  have ht := lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp hu'))
  refine .inr ⟨(toMat u).trace⁻¹ • toMat u,⟨hp.smul (inv_nonneg.mpr ht.le),?_,?_⟩,?_⟩
  · rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  · intro i hi
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,he i hi]
    field_simp
  · rw [unit,show ofMat ((toMat u).trace⁻¹ • toMat u) = (toMat u).trace⁻¹ • u by
      exact congrArg ((toMat u).trace⁻¹ • ·) (ofMat_toMat u),
      norm_smul,hn,mul_one,Real.norm_of_nonneg (by positivity),smul_smul,inv_mul_cancel₀
      (inv_ne_zero ht.ne'),one_smul]

private theorem support_error (hT : ∀ u ∈ translated v x, ‖u‖ ≤ 1) (A : Mat d) :
    |support (translated v x) A - ‖(sectionAt v x).proj (ofMat A)‖| ≤ translation (base v) A := by
  let K := sectionAt v x
  have hh := support_attain K (ofMat A)
  have hl := abs_le.mp (le_refl (translation (base v) A))
  have hv := abs_nonneg ⟪ofMat A,base v⟫
  unfold translation at *
  have hz := zero_mem v x
  rw [abs_le]
  constructor
  · by_cases he : K.energy (ofMat A) = 0
    · rw [unitProj_zero _ _ he,inner_zero_right] at hh
      change _ ≤ support (translated v x) A - ‖K.proj (ofMat A)‖
      linarith only [hh,hv,(support_bounds hT hz A).1]
    have ht := le_supOnE hT (ofMat A) (unit_translated (unitProj_mem K (ofMat A))
      (unitProj_norm K (ofMat A) he))
    rw [inner_sub_right,hh] at ht
    change _ ≤ supOnE (translated v x) (ofMat A) - ‖K.proj (ofMat A)‖
    linarith only [hl.2,ht]
  · rw [sub_le_iff_le_add]
    refine csSup_le ⟨_,0,hz,rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    dsimp only
    rcases hu with rfl|⟨X,hX,rfl⟩
    · rw [inner_zero_right];positivity
    rw [inner_sub_right]
    linarith only [support_pair (sectionAt v x) (ofMat A) (section_unit hX),hl.1]

theorem centered_error (hd : 0 < d) (hT : ∀ u ∈ translated v x, ‖u‖ ≤ 1) (A : Mat d) :
    |support (translated v x) (centerSpectrum A) - ‖(sectionAt v x).proj (ofMat A)‖| ≤
      translation (base v) (centerSpectrum A) + Spectral.cost A := by
  refine (abs_sub_le _ ‖(sectionAt v x).proj (ofMat (centerSpectrum A))‖ _).trans
    (add_le_add (support_error hT _) ?_)
  have h := (sectionAt v x).proj_lipschitz.dist_le_mul (ofMat (centerSpectrum A)) (ofMat A)
  rw [NNReal.coe_one,one_mul,dist_comm (ofMat _),dist_eq_norm (ofMat _) (ofMat _)] at h
  rw [← Real.dist_eq]
  exact (dist_norm_norm_le _ _).trans (h.trans (cost_norm hd _))

theorem mean_error (hd : 1000000 ≤ d) (hl : 10^20 ≤ log d) (hs : Reference (base v))
    (hT : ∀ u ∈ translated v x, ‖u‖ ≤ 1) (hq : |q| ≤ 1) (hp : |p| ≤ 1) :
    |(∫ g, support (translated v x) (correctedGOE q p g) ∂stdGaussian (MatE d)) -
      ∫ g, ‖(sectionAt v x).proj (ofMat (polyGOE q p g))‖ ∂stdGaussian (MatE d)| ≤ 5000000 := by
  have hd' : 2 ≤ d := by omega
  have hz := zero_mem v x
  have hi : Integrable (fun g => support (translated v x) (correctedGOE q p g)) (stdGaussian (MatE d)) := by
    refine (corrected_int hd' hq hp).mono'
      ((support_continuous hT hz).measurable.comp (corrected_meas d q p)).aestronglyMeasurable
      (.of_forall fun g => ?_)
    change ‖support _ (correctedGOE q p g)‖ ≤ _
    have h := support_bounds hT hz (correctedGOE q p g)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  obtain ⟨ht,hb⟩ := translation_mean hd hl hs hq hp
  obtain ⟨hc,hh⟩ := cost_poly (show 0 < d by omega) hq hp
  rw [← integral_sub hi (PilotWidth.Shift.poly_proj_int _ hd' hq hp),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (ht.fun_add hc) (.of_forall fun g => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact centered_error (by omega) hT (polyGOE q p g)
  rw [integral_add ht hc]
  linarith only [hb,hh]

end EllipsoidFitting.CriticalCLT.Offset.Score
