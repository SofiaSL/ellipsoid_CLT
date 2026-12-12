import roadmap.ellipsoid_clt_level_shift_process
import roadmap.ellipsoid_clt_shift_step
import roadmap.ellipsoid_clt_level_average

/-!
# Shifted mean loss at a fixed level

Projection uses the sum of two independent probes. Gaussian translation
acts only on the first coordinate, using the fresh row at the chosen level.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level.Shift
open TighterWindow Spectral
open RowVariation (weightedPart)
open PilotWidth (cutoffTime)
open PilotWidth.Shift (law Pair U Z probe probe_meas probe_lp energy_int cutoff_nonneg)
open private PilotWidth.Shift.drop_meas from roadmap.ellipsoid_clt_shift_integrable
variable {d : ℕ} (θ : ℝ)

theorem histories : Histories θ := by
  intro d m l i s q
  have hm : Measurable
      (fun p : ((Fin m → Fin d → ℝ) × (Fin d → ℝ)) × Pair d =>
      (cone θ p.1.1 l).drop (cutoffTime (cone θ p.1.1 l)) (probe i s q p.2)
        (rowVector θ p.1.2)) := by
    unfold cone
    refine PilotWidth.Shift.drop_meas l ?_
      ((probe_meas i s q).comp measurable_snd)
      ((continuous_rowVector θ).measurable.comp (by fun_prop))
    unfold history
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := law d)).measurable.const_mul _

variable (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ)

theorem drop_int (g : Fin d → ℝ) :
    Integrable (fun p => K.drop (cutoffTime K) (probe i s q p) (rowVector θ g)) (law d) := by
  have hm : Measurable (fun p => K.drop (cutoffTime K) (probe i s q p) (rowVector θ g)) :=
    by
      simpa only [Function.comp_def] using (K.drop_continuous (cutoffTime K)).measurable.comp
        ((probe_meas (d:=d) i s q).prodMk (measurable_const (a:=rowVector θ g)))
  refine (energy_int K i s q).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun p => (K.drop_bounds (cutoff_nonneg K) _ _).1) (.of_forall fun p => ?_)
  linarith only [K.drop_le_full (cutoff_nonneg K) (probe i s q p) (rowVector θ g),
    (K.cut (rowVector θ g)).energy_nonneg (probe i s q p),K.energy_nonneg (probe i s q p)]

theorem cut_bound (g : Fin d → ℝ) : U (K.cut (rowVector θ g)) i s q ≤ U K i s q - J θ K i s q g := by
  rw [U,U,J,← integral_const_mul,← integral_sub (energy_int K _ _ _)
    ((drop_int θ K i s q g).const_mul _)]
  refine integral_mono (energy_int _ i s q) ((energy_int K _ _ _).sub
    ((drop_int θ K i s q g).const_mul _)) fun p => ?_
  exact le_sub_comm.mpr (K.drop_le_full (cutoff_nonneg K) (probe i s q p) (rowVector θ g))

theorem loss_second (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (fun g => J θ K i s q g ^ 2) (standardPointLaw d) ∧
    (∫ g, J θ K i s q g ^ 2 ∂standardPointLaw d) ≤
      4*((cutoffTime K)^2*(1+θ^2/(2*(d:ℝ)))/(d:ℝ)^2)*U K i s q := by
  let μ := (law d).map (probe i s q)
  have hm := (probe_meas (d:=d) i s q).aemeasurable (μ:=law d)
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hi : Integrable K.energy μ :=
    (integrable_map_measure K.continuous_energy.aestronglyMeasurable hm).mpr (energy_int K i s q)
  obtain ⟨h1,h2⟩ := truncated_second θ K hd (cutoff_nonneg K) hs hi
  have he (g : Fin d → ℝ) :
      J θ K i s q g ^ 2 = 4*(∫ x, truncated θ K (cutoffTime K) x g ∂μ)^2 := by
    have h : Measurable (fun x => truncated θ K (cutoffTime K) x g) :=
      by
        simpa only [Function.comp_def,id_eq] using (truncated_measurable θ K (cutoffTime K)).comp
          (measurable_id.prodMk (measurable_const (a:=g)))
    unfold μ
    rw [integral_map hm h.aestronglyMeasurable,J,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
    rfl
  simp_rw [he]
  refine ⟨h1.const_mul _,?_⟩
  rw [integral_const_mul,mul_assoc]
  unfold μ at h2
  rw [integral_map hm K.continuous_energy.aestronglyMeasurable] at h2
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

theorem J_integrable (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (J θ K i s q) (standardPointLaw d) := by
  have hm : Measurable (J θ K i s q) := by
    have h : Measurable (fun p : (Fin d → ℝ) × Pair d =>
        K.drop (cutoffTime K) (probe i s q p.2) (rowVector θ p.1)) :=
      by
        simpa only [Function.comp_def] using (K.drop_continuous (cutoffTime K)).measurable.comp
          (show Measurable (fun p : (Fin d → ℝ) × Pair d => (probe i s q p.2,rowVector θ p.1))
            from ((probe_meas i s q).comp measurable_snd).prodMk
              ((continuous_rowVector θ).measurable.comp measurable_fst))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := law d)).measurable.const_mul _
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (loss_second θ K i s q hd hs).1).integrable (by norm_num)

private abbrev probeTime (d : ℕ) (T : ℝ) :=
  (law d).prod (volume.restrict (Ioc 0 T))

private def halfLoss (g : Fin d → ℝ) :=
  ∫ p, K.drop (cutoffTime K) (probe i s q p) (rowVector θ g) ∂law d

private theorem speed_int (g : Fin d → ℝ) :
    let F := fun p : Pair d × ℝ => Level.speed θ K g (probe i s q p.1) p.2
    let μ := probeTime d (cutoffTime K)
    Integrable F μ ∧ (∫ p, F p ∂μ) = halfLoss θ K i s q g := by
  intro F μ
  let T := cutoffTime K
  have hi (x : Pair d) (a : MatE d) : IntegrableOn (K.ray 0 (probe i s q x) a) (Ioc 0 (cutoffTime K)) :=
    (K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (x) : (∫ t in Ioc 0 (cutoffTime K), F (x,t)) = K.drop T (probe i s q x) (rowVector θ g) := by
    rw [K.drop_integral (cutoff_nonneg K)]
    exact integral_add (hi x _) (hi x _)
  have hn (x t) : 0 ≤ F (x,t) := add_nonneg (K.ray_nonneg _ _ _ _) (K.ray_nonneg _ _ _ _)
  have hm : Measurable F := by
    simpa only [Function.comp_def,F] using (Level.speed_continuous θ K g).measurable.comp
      (show Measurable (fun p : Pair d × ℝ => (probe i s q p.1,p.2)) from
        ((probe_meas i s q).comp measurable_fst).prodMk measurable_snd)
  have h : Integrable F μ := by
    refine (integrable_prod_iff (f := F) hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun x => (hi x _).add (hi x _),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),he]
    exact drop_int θ K i s q g
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp_rw [he]
  rfl

private theorem rise_lp (g : Fin d → ℝ) (σ : ℝ) (b : MatE d) :
    MemLp (fun p => Level.rise θ K g σ (probe i s q p - b)) 2 (law d) := by
  have hm : Measurable (fun p : Pair d => Level.rise θ K g σ (probe i s q p - b)) :=
    (Level.rise_continuous θ K g σ).measurable.comp ((probe_meas i s q).sub measurable_const)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hx : MemLp (fun p => probe i s q p - b) 2 (law d) :=
    (probe_lp i s q _ (by norm_num)).sub (memLp_const _)
  refine ((hx.integrable_norm_pow (p:=2) (by decide)).const_mul ((|σ| * ‖rowVector θ g‖)^2)).mono_nonneg
    ((hm.pow_const 2).aestronglyMeasurable) (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x => ?_)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ((le_abs_self _).trans ?_) (by positivity)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (K.proj_norm_le _) (norm_nonneg _))) (abs_nonneg _)

private def piece (K : SectionCone (MatE d)) (g : Fin d → ℝ) (z x : MatE d) (t σ : ℝ) :=
  Level.weight θ t g x * Level.rise θ K g σ z

private theorem piece_nonneg (g : Fin d → ℝ) (z x : MatE d) (t σ : ℝ) :
    0 ≤ piece θ K g z x t σ := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

private theorem piece_int (g : Fin d → ℝ) (t σ : ℝ) :
    Integrable (fun p => piece θ K g (probe i s q p) p.1 t σ) (law d) := by
  have h := rise_lp θ K i s q g σ 0
  simp only [sub_zero] at h
  exact ((Level.weight_L2 θ g t).comp_measurePreserving measurePreserving_fst).integrable_mul h

private theorem shift_integral (g : Fin d → ℝ) (t σ : ℝ) :
    Integrable (fun p => Level.rise θ K g σ (probe i s q p - t • rowVector θ g)) (law d) ∧
    (∫ p, Level.rise θ K g σ (probe i s q p - t • rowVector θ g) ∂law d) =
      ∫ p, piece θ K g (probe i s q p) p.1 t σ ∂law d := by
  have h := (rise_lp θ K i s q g σ (t • rowVector θ g)).integrable (by norm_num)
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h,integral_prod_symm _ (piece_int θ K i s q g t σ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hm : Continuous (fun x => Level.rise θ K g σ (x+q • Z i s y)) :=
    (Level.rise_continuous θ K g σ).comp (continuous_id.add continuous_const)
  simpa only [probe,piece,sub_add_eq_add_sub] using probe_translate θ t g hm.measurable

private def both (K : SectionCone (MatE d)) (g : Fin d → ℝ) (z x : MatE d) (t : ℝ) :=
  piece θ K g z x t 1 + piece θ K g z x (-t) (-1)

private theorem speed_eq (g : Fin d → ℝ) (t : ℝ) :
    (∫ p, both θ K g (probe i s q p) p.1 t ∂law d) =
      ∫ p, Level.speed θ K g (probe i s q p) t ∂law d := by
  have he (x : MatE d) : Level.speed θ K g x t =
      Level.rise θ K g 1 (x-t • rowVector θ g) + Level.rise θ K g (-1) (x-(-t) • rowVector θ g) := by
    simp [Level.speed,SectionCone.ray,Level.rise]
  simp_rw [he]
  unfold both
  rw [integral_add (piece_int θ K i s q g t 1) (piece_int θ K i s q g (-t) (-1)),
    integral_add (shift_integral θ K i s q g t 1).1 (shift_integral θ K i s q g (-t) (-1)).1,
    (shift_integral θ K i s q g t 1).2,(shift_integral θ K i s q g (-t) (-1)).2]

private theorem both_meas :
    Measurable (fun p : (Fin d → ℝ) × Pair d × ℝ =>
      both θ K p.1 (probe i s q p.2.1) p.2.1.1 p.2.2) := by
  have h := K.continuous_proj.measurable
  have h' := (continuous_rowVector (d:=d) θ).measurable
  have hp := probe_meas (d:=d) i s q
  unfold both piece Level.weight Level.rise
  fun_prop

private theorem both_nonneg (g : Fin d → ℝ) (z x : MatE d) (t : ℝ) :
    0 ≤ both θ K g z x t :=
  add_nonneg (piece_nonneg θ _ _ _ _ _ _) (piece_nonneg θ _ _ _ _ _ _)

private theorem both_pair (g : Fin d → ℝ) :
    let F := fun p : Pair d × ℝ => both θ K g (probe i s q p.1) p.1.1 p.2
    Integrable F (probeTime d (cutoffTime K)) ∧
      (∫ p, F p ∂probeTime d (cutoffTime K)) = halfLoss θ K i s q g := by
  intro F
  have hm : Measurable F := by
    simpa only [Function.comp_def,F] using (both_meas θ K i s q).comp
      (show Measurable (fun p : Pair d × ℝ => (g,p)) from measurable_const.prodMk measurable_id)
  obtain ⟨hi,he⟩ := speed_int θ K i s q g
  have hn (x t) : 0 ≤ F (x,t) := both_nonneg θ _ _ _ _ _
  have hh (t) : (∫ x, F (x,t) ∂law d) =
      ∫ x, Level.speed θ K g (probe i s q x) t ∂law d := speed_eq θ K i s q g t
  have h : Integrable F (probeTime d (cutoffTime K)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall (fun t => (piece_int θ K i s q g t 1).add
        (piece_int θ K i s q g (-t) (-1))),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _ _),hh]
    exact hi.integral_prod_right
  refine ⟨h,?_⟩
  rw [integral_prod_symm _ h]
  simp_rw [hh]
  rw [← he,integral_prod_symm _ hi]

private theorem both_full (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (fun p : (Fin d → ℝ) × Pair d × ℝ =>
      both θ K p.1 (probe i s q p.2.1) p.2.1.1 p.2.2)
      ((standardPointLaw d).prod (probeTime d (cutoffTime K))) := by
  refine (integrable_prod_iff (both_meas θ K i s q).aestronglyMeasurable).mpr
    ⟨.of_forall fun g => (both_pair θ K i s q g).1,?_⟩
  simp_rw [Real.norm_of_nonneg (both_nonneg θ K _ _ _ _),fun g => (both_pair θ K i s q g).2]
  have h := (J_integrable θ K i s q hd hs).div_const 2
  simp only [J,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h
  exact h

private theorem one_part (z x : MatE d) (t σ : ℝ) :
    rowPart θ (σ • toMat (K.proj z)) (symPart (toMat x)) t =
      ((∫ g, piece θ K g z x t σ ∂standardPointLaw d : ℝ):ℂ) := by
  unfold rowPart weightedPart piece
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  have he : rowPair θ (σ • toMat (K.proj z)) g = σ*⟪rowVector θ g,K.proj z⟫ := by
    rw [rowPair,frobInner_comm,frobInner_smul_left,rowVector,real_inner_comm,inner_ofMat]
  rw [he,weight_eq,Complex.ofReal_mul,Complex.ofReal_exp]
  rfl

private theorem paired_eq (z x : MatE d) (t : ℝ)
    (hi : Integrable (fun g => both θ K g z x t) (standardPointLaw d)) :
    paired θ K z x t = ∫ g, both θ K g z x t ∂standardPointLaw d := by
  have hm (u σ : ℝ) : Continuous (fun g => piece θ K g z x u σ) := by
    have h := continuous_rowVector (d := d) θ
    unfold piece Level.weight Level.rise
    fun_prop
  have hn (g : Fin d → ℝ) (u σ : ℝ) : 0 ≤ piece θ K g z x u σ := piece_nonneg θ _ _ _ _ _ _
  have h1 := hi.mono_nonneg (hm t 1).aestronglyMeasurable
    (.of_forall fun g => hn g t 1) (.of_forall fun g => le_add_of_nonneg_right (hn g (-t) (-1)))
  have h2 := hi.mono_nonneg (hm (-t) (-1)).aestronglyMeasurable
    (.of_forall fun g => hn g (-t) (-1)) (.of_forall fun g => le_add_of_nonneg_left (hn g t 1))
  have he := one_part θ K z x t 1
  have he' := one_part θ K z x (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  unfold paired both
  rw [he,he',integral_add h1 h2,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

def proxy (p : Pair d) := 2*∫ t in Ioc 0 (cutoffTime K), paired θ K (probe i s q p) p.1 t

theorem proxy_nonneg (p : Pair d) : 0 ≤ proxy θ K i s q p := by
  refine mul_nonneg (by norm_num) (integral_nonneg fun t => ?_)
  have he := one_part θ K (probe i s q p) p.1 t 1
  have he' := one_part θ K (probe i s q p) p.1 (-t) (-1)
  rw [one_smul] at he
  rw [neg_one_smul] at he'
  rw [paired,he,he',Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]
  exact add_nonneg (integral_nonneg fun _ => piece_nonneg θ _ _ _ _ _ _)
    (integral_nonneg fun _ => piece_nonneg θ _ _ _ _ _ _)

/-- The shifted truncated mean loss is the average of the paired transform.
Paper: Successive sections, Section 6, equation (13). -/
theorem mean_loss (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (proxy θ K i s q) (law d) ∧
    (∫ g, J θ K i s q g ∂standardPointLaw d) = ∫ p, proxy θ K i s q p ∂law d := by
  have h := both_full θ K i s q hd hs
  have he : (fun p : Pair d × ℝ => paired θ K (probe i s q p.1) p.1.1 p.2)
      =ᵐ[probeTime d (cutoffTime K)]
      (fun p => ∫ g, both θ K g (probe i s q p.1) p.1.1 p.2 ∂standardPointLaw d) := by
    filter_upwards [h.prod_left_ae] with p hp
    exact paired_eq θ K _ _ _ hp
  have hi := h.integral_prod_right.congr he.symm
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  unfold J proxy
  rw [integral_const_mul,integral_const_mul,← integral_prod _ hi, integral_congr_ae he,
    ← integral_prod_symm _ h, integral_prod _ h]
  exact congrArg (2 * ·) (integral_congr_ae (.of_forall fun g => (both_pair θ K i s q g).2.symm))

end EllipsoidFitting.CriticalCLT.Level.Shift
