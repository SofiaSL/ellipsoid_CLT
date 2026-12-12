import roadmap.ellipsoid_clt_level_free
import roadmap.ellipsoid_clt_level_shift_step

/-!
# Nested uncapped widths and first variation

An inclusion of cones controls the squared distance of projections
by their energy difference. This proves nonnegativity of the cap
gap, monotonicity in the prefix and the basic shifted width bounds.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Free
open TighterWindow Spectral
open PilotWidth (cutoffTime offset band)
open PilotWidth.Shift (law Pair sign clipped clipped_meas clip_lp cutoff_nonneg clip_int clipped_bound)
open private PilotWidth.Shift.drop_meas_aux from roadmap.ellipsoid_clt_shift_integrable
open private PilotWidth.Shift.ordinary_energy from roadmap.ellipsoid_clt_shift_initial

variable {d m l : ℕ} {a : ℝ} {K C : SectionCone (MatE d)}

theorem projection_gap (hin : ∀ x ∈ C, x ∈ K) (g : MatE d) :
    ‖K.proj g-C.proj g‖^2 ≤ K.energy g-C.energy g := by
  have hp := K.proj_polar g _ (hin _ (C.proj_mem g))
  rw [inner_sub_left,C.inner_proj] at hp
  rw [norm_sub_sq_real,K.energy_eq,C.energy_eq]
  linarith only [hp]

theorem energy_mono (hin : ∀ x ∈ C, x ∈ K) (g : MatE d) : C.energy g ≤ K.energy g :=
  sub_nonneg.mp ((sq_nonneg _).trans (projection_gap hin g))

theorem base_int (K : SectionCone (MatE d)) : Integrable K.energy (stdGaussian (MatE d)) :=
  integrable_norm_sq_matE.mono_nonneg K.continuous_energy.aestronglyMeasurable
    (.of_forall K.energy_nonneg) (.of_forall K.energy_le)

theorem gap_nonneg (hd : 4 < (d:ℝ)) (ha : a < d) (v : Fin m → Fin d → ℝ) (l : ℕ) :
    0 ≤ gap a v l := by
  apply sub_nonneg.mpr
  exact integral_mono (base_int _) (base_int _) (energy_mono fun _ => cone_subset_free hd ha v l)

theorem gap_meas (a : ℝ) (l : ℕ) :
    Measurable (fun v : Fin m → Fin d → ℝ => gap a v l) := by
  have hm : Measurable (fun v : Fin m → Fin d → ℝ => history a v) := by unfold history;fun_prop
  refine (free_dimension_meas a l).sub ?_
  have hi := (PilotWidth.offset_measurable l).comp hm
  simpa only [Function.comp_def,offset,sub_add_cancel,cone] using
    hi.add_const (haarCenter d-l)

theorem band_meas (a : ℝ) (l : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | Band a v l} := by
  have hm : Measurable (fun v : Fin m → Fin d → ℝ => history a v) := by unfold history;fun_prop
  exact (measurableSet_le ((PilotWidth.offset_measurable l).comp hm).abs measurable_const).inter
    (measurableSet_le (gap_meas a l) measurable_const)

theorem abs_weight (d : ℕ) (s : Bool) : |weight d s| = (log d^80)⁻¹ := by
  cases s <;> simp [weight,PilotWidth.Shift.sign,abs_div,abs_of_nonneg
    (pow_nonneg (PilotWidth.Shift.log_nonneg d) 80),one_div]

theorem Z_meas (i s : Bool) : Measurable (Z (d:=d) i s) :=
  by have hc := clipped_meas (d:=d) i;unfold Z;fun_prop

theorem probe_meas (i s : Bool) (q : ℝ) : Measurable (probe (d:=d) i s q) :=
  by have hc := Z_meas (d:=d) i s;unfold probe;fun_prop

theorem Z_lp (i s : Bool) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (Z (d:=d) i s) p (stdGaussian (MatE d)) :=
  (IsGaussian.memLp_id (stdGaussian (MatE d)) p hp).add ((clip_lp i p).const_smul (weight d s))

theorem probe_lp (i s : Bool) (q : ℝ) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (probe i s q) p (law d) :=
  ((IsGaussian.memLp_id (stdGaussian (MatE d)) p hp).comp_measurePreserving measurePreserving_fst).add
    (((Z_lp i s p hp).comp_measurePreserving measurePreserving_snd).const_smul q)

theorem energy_int (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ) :
    Integrable (fun p => K.energy (probe i s q p)) (law d) :=
  ((probe_lp i s q _ (by norm_num)).integrable_norm_pow (p := 2) (by decide)).mono_nonneg
    (K.continuous_energy.measurable.comp (probe_meas i s q)).aestronglyMeasurable
    (.of_forall fun _ => K.energy_nonneg _) (.of_forall fun _ => K.energy_le _)


theorem nested (a : ℝ) {d m : ℕ} (k l : ℕ) (v : Fin m → Fin d → ℝ) (i s : Bool) (q : ℝ)
    (hk : k ≤ l) : U (free a v l) i s q ≤ U (free a v k) i s q :=
  integral_mono (energy_int _ _ _ _) (energy_int _ _ _ _)
    (fun p => energy_mono (fun _ => free_subset a v hk) (probe i s q p))

theorem histories (θ : ℝ) : Histories θ := by
  intro d m l i s q
  let V := fun p : ((Fin m → Fin d → ℝ) × (Fin d → ℝ)) × Pair d => p.1.1
  have hv : Measurable V := by unfold V;fun_prop
  have hK := free_dimension_meas (m:=m) (d:=d) θ l
  have hT : Measurable (fun p => cutoffTime (free θ (V p) l)) := by
    unfold cutoffTime
    exact measurable_const.div ((hK.comp hv).sqrt.div_const (d:ℝ))
  have hm : Measurable
      (fun p : ((Fin m → Fin d → ℝ) × (Fin d → ℝ)) × Pair d =>
      (free θ p.1.1 l).drop (cutoffTime (free θ p.1.1 l)) (probe i s q p.2)
        (rowVector θ p.1.2)) := by
    refine PilotWidth.Shift.drop_meas_aux (K:=fun p => free θ (V p) l) ?_ hT
      (fun _ => cutoff_nonneg _) ((probe_meas i s q).comp measurable_snd)
      ((continuous_rowVector θ).measurable.comp (by fun_prop))
    intro f hf
    simpa only [Function.comp_def] using (free_energy_meas θ l).comp (hv.prodMk hf)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := law d)).measurable.const_mul _

variable (K : SectionCone (MatE d)) (i s : Bool)
private theorem perturbation (p : Pair d) (q : ℝ) :
    K.energy (probe i s q p) - (K.energy (p.1+q • p.2) +
      (2*(q*weight d s))*⟪clipped i p.2,K.proj (p.1+q • p.2)⟫) ∈
      Icc 0 ((q*weight d s)^2*(72*d)^2) := by
  have he : probe i s q p = p.1+q • p.2 + (q*weight d s) • clipped i p.2 := by
    rw [probe,Z,smul_add,smul_smul,add_assoc]
  have hh := K.energy_error (p.1+q • p.2) ((q*weight d s) • clipped i p.2)
  rw [← he,real_inner_smul_right,real_inner_comm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ← mul_assoc,sub_sub] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (clipped_bound i p.2) _) (sq_nonneg _))⟩

theorem U_lower {q : ℝ} (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    (1+q^2)*K.dimension + (2*(q*weight d s))*
      (∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) ≤ U K i s q := by
  obtain ⟨hi,he⟩ := PilotWidth.Shift.ordinary_energy K q
  have hj := (clip_int K i hd hl hq).const_mul (2*(q*weight d s))
  rw [← he,← integral_const_mul,← integral_add hi hj]
  exact integral_mono (hi.fun_add hj) (energy_int K i s q)
    (fun p => sub_nonneg.mp (perturbation K i s p q).1)

theorem U_upper {q : ℝ} (hd : 2 ≤ d) (hl : 10^20 ≤ log d) (hq : q ∈ Icc (0:ℝ) 1) :
    U K i s q ≤ (1+q^2)*K.dimension + (2*(q*weight d s))*
      (∫ p, ⟪clipped i p.2,K.proj (p.1 + q • p.2)⟫ ∂law d) + (q*weight d s)^2*(72*d)^2 := by
  obtain ⟨hi,he⟩ := PilotWidth.Shift.ordinary_energy K q
  have hj := (clip_int K i hd hl hq).const_mul (2*(q*weight d s))
  have hc := integrable_const (μ:=law d) ((q*weight d s)^2*(72*d)^2)
  apply (integral_mono (energy_int K i s q) ((hi.fun_add hj).fun_add hc)
    (fun p => sub_le_iff_le_add'.mp (perturbation K i s p q).2)).trans_eq
  rw [integral_add (hi.fun_add hj) hc,integral_add hi hj,integral_const_mul,he,
    integral_const,probReal_univ,one_smul]

end EllipsoidFitting.CriticalCLT.Level.Free
