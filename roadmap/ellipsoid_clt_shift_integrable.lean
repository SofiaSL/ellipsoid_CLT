import roadmap.ellipsoid_clt_late_lipschitz
import roadmap.ellipsoid_clt_shift_process

/-!
# Measurability and integrability of shifted projection losses

A truncated line minimum can be tested on a countable dense set after
clamping its argument. This gives joint measurability even when the
truncation level depends on the past rows.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Shift
open TighterWindow Spectral RowVariation GOE.Mixed
open private RowVariation.energy_eq from roadmap.ellipsoid_clt_row_variation
variable {d m : ℕ}

/-! ## Joint dependence on the history -/

private theorem energy_meas (l : ℕ) :
    Measurable (fun z : MatE d × (Fin m → Fin d → ℝ) => (prefixCone z.2 l).energy z.1) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u:=fun x v => (prefixCone v l).energy x) (fun v => (prefixCone v l).continuous_energy) ?_
  intro x
  have h := SupportAlignment.measurable_energy (m:=m) l (toMat x)
  simp_rw [RowVariation.energy_eq] at h
  exact h

private theorem low_iff (K : SectionCone (MatE d)) (x a : MatE d) {T : ℝ} (hT : 0 ≤ T)
    (r : ℝ) :
    sInf ((fun t : ℝ => K.energy (x+t • a)) '' Icc (-T) T) < r ↔
    ∃ n : ℕ, K.energy (x+max (-T) (min T (TopologicalSpace.denseSeq ℝ n)) • a) < r := by
  constructor
  · intro h
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (neg_le_self hT))
      (K.continuous_energy.comp (show Continuous (fun t : ℝ => x+t • a) by fun_prop)).continuousOn
    have he : sInf ((fun t : ℝ => K.energy (x+t • a)) '' Icc (-T) T) = K.energy (x+t • a) := by
      apply IsLeast.csInf_eq
      refine ⟨mem_image_of_mem _ ht,?_⟩
      rintro _ ⟨u,hu,rfl⟩; exact hm hu
    rw [he] at h
    have hs : IsOpen {u : ℝ | K.energy (x+max (-T) (min T u) • a) < r} :=
      isOpen_lt (K.continuous_energy.comp (by fun_prop)) continuous_const
    exact (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open hs
      ⟨t,by simpa only [mem_ofPred_eq,min_eq_right ht.2,max_eq_right ht.1] using h⟩
  · rintro ⟨n,hn⟩
    refine lt_of_le_of_lt (csInf_le ?_ (mem_image_of_mem _ ?_)) hn
    · refine ⟨0,?_⟩
      rintro _ ⟨_,_,rfl⟩;exact K.energy_nonneg _
    · exact ⟨le_max_left _ _,max_le (neg_le_self hT) (min_le_left _ _)⟩

private theorem drop_meas_aux {Ω : Type*} [MeasurableSpace Ω]
    {K : Ω → SectionCone (MatE d)} {T : Ω → ℝ} {x a : Ω → MatE d}
    (hK : ∀ f : Ω → MatE d, Measurable f → Measurable (fun z => (K z).energy (f z)))
    (ht : Measurable T) (ht' : ∀ z, 0 ≤ T z) (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun z => (K z).drop (T z) (x z) (a z)) := by
  unfold SectionCone.drop
  refine ((hK x hx).sub ?_).div_const _
  apply measurable_of_Iio
  intro r
  change MeasurableSet {z | sInf ((fun t : ℝ => (K z).energy
    (x z + t • a z)) '' Icc (-(T z)) (T z)) < r}
  simp_rw [low_iff _ _ _ (ht' _),ofPred_exists]
  refine MeasurableSet.iUnion fun n => measurableSet_lt ?_ measurable_const
  exact hK _ (hx.add ((ht.neg.max (ht.min measurable_const)).smul ha))

theorem log_nonneg (d : ℕ) : 0 ≤ log d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  exact Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ))

theorem cutoff_nonneg (K : SectionCone (MatE d)) : 0 ≤ cutoffTime K :=
  div_nonneg (log_nonneg _) (by positivity)

private theorem cutoff_meas {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → Fin m → Fin d → ℝ} (l : ℕ) (hv : Measurable v) :
    Measurable (fun z => cutoffTime (prefixCone (v z) l)) := by
  have h : Measurable (fun z => (prefixCone (v z) l).dimension) := by
    have he : (fun z => (prefixCone (v z) l).dimension) =
        fun z => offset l (v z) + (haarCenter d - l) := by
      ext;rw [offset,sub_add_cancel]
    rw [he]
    exact ((offset_measurable _).comp hv).add_const _
  unfold cutoffTime
  exact measurable_const.div (h.sqrt.div_const (d:ℝ))

private theorem comp_aux {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β → ℝ)
    (hf : Measurable (fun p : β × α => f p.2 p.1)) {v : Ω → α} {x : Ω → β}
    (hv : Measurable v) (hx : Measurable x) : Measurable (fun z => f (v z) (x z)) :=
  hf.comp (hx.prodMk hv)

private theorem at_energy_meas {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → Fin m → Fin d → ℝ} {x : Ω → MatE d} (l : ℕ)
    (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun z => (prefixCone (v z) l).energy (x z)) :=
  comp_aux (fun u => (prefixCone u l).energy) (energy_meas l) hv hx

private theorem drop_meas {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → Fin m → Fin d → ℝ} {x a : Ω → MatE d} (l : ℕ)
    (hv : Measurable v) (hx : Measurable x) (ha : Measurable a) :
    Measurable (fun z => (prefixCone (v z) l).drop (cutoffTime (prefixCone (v z) l)) (x z) (a z)) := by
  exact drop_meas_aux (K:=fun z => prefixCone (v z) l)
    (fun _ hf => at_energy_meas l hv hf) (cutoff_meas l hv) (fun _ => cutoff_nonneg _) hx ha

theorem histories : Histories := by
  intro d m l i s q
  have hm : Measurable
      (fun p : ((Fin m → Fin d → ℝ) × (Fin d → ℝ)) × Pair d =>
      (prefixCone p.1.1 l).drop (cutoffTime (prefixCone p.1.1 l)) (probe i s q p.2)
        (rowVector p.1.2)) :=
    drop_meas l (by fun_prop) ((probe_meas i s q).comp measurable_snd)
      (continuous_rowVector.measurable.comp (by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := law d)).measurable.const_mul _

theorem test_eq (i : Bool) (g : MatE d) : test i g = ofMat (Late.test i g) := by
  cases i <;> rfl

theorem clipped_bound (i : Bool) (g : MatE d) : ‖clipped i g‖ ≤ 72*d := by
  by_cases hg : g ∈ Good d
  · rw [clipped,Set.indicator_of_mem hg,test_eq]
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · have h : ofMat (Late.test i g) = 0 := Subsingleton.elim _ _
      rw [h,norm_zero]; positivity
    exact Late.score_good hd i hg
  · rw [clipped,Set.indicator_of_notMem hg,norm_zero]; positivity

theorem clip_lp (i : Bool) (p : ENNReal) :
    MemLp (clipped (d:=d) i) p (stdGaussian (MatE d)) :=
  MemLp.of_bound (clipped_meas i).aestronglyMeasurable _ (.of_forall (clipped_bound i))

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

theorem nested : Nested := by
  intro d m k l v i s q hk
  exact integral_mono (energy_int _ _ _ _) (energy_int _ _ _ _) fun p => by
    let A := prefixCone v l
    let B := prefixCone v k
    let g := probe i s q p
    have h : A.proj g ∈ B := by
      obtain ⟨h1,h2,h3⟩ := (mem_prefixCone _ _ _).mp (A.proj_mem g)
      exact (mem_prefixCone _ _ _).mpr ⟨h1,h2,fun j hj => h3 j (hj.trans_le hk)⟩
    have hp := B.proj_polar g _ h
    rw [inner_sub_left,A.inner_proj] at hp
    change A.energy g ≤ B.energy g
    rw [A.energy_eq,B.energy_eq]
    nlinarith only [hp,real_inner_le_norm (B.proj g) (A.proj g),sq_nonneg (‖A.proj g‖-‖B.proj g‖)]

variable (K : SectionCone (MatE d)) (i s : Bool) (q : ℝ)

theorem drop_int (g : Fin d → ℝ) :
    Integrable (fun p => K.drop (cutoffTime K) (probe i s q p) (rowVector g)) (law d) := by
  have hm : Measurable (fun p => K.drop (cutoffTime K) (probe i s q p) (rowVector g)) :=
    by
      simpa only [Function.comp_def] using (K.drop_continuous (cutoffTime K)).measurable.comp
        ((probe_meas (d:=d) i s q).prodMk (measurable_const (a:=rowVector g)))
  refine (energy_int K i s q).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun p => (K.drop_bounds (cutoff_nonneg K) _ _).1) (.of_forall fun p => ?_)
  linarith only [K.drop_le_full (cutoff_nonneg K) (probe i s q p) (rowVector g),
    (K.cut (rowVector g)).energy_nonneg (probe i s q p),K.energy_nonneg (probe i s q p)]

theorem cut_bound (g : Fin d → ℝ) : U (K.cut (rowVector g)) i s q ≤ U K i s q - J K i s q g := by
  rw [U,U,J,← integral_const_mul,← integral_sub (energy_int K _ _ _)
    ((drop_int K i s q g).const_mul _)]
  refine integral_mono (energy_int _ i s q) ((energy_int K _ _ _).sub
    ((drop_int K i s q g).const_mul _)) fun p => ?_
  exact le_sub_comm.mpr (K.drop_le_full (cutoff_nonneg K) (probe i s q p) (rowVector g))

theorem loss_second (hd : 0 < d) (hs : ∀ x ∈ K, (toMat x).IsHermitian) :
    Integrable (fun g => J K i s q g ^ 2) (standardPointLaw d) ∧
    (∫ g, J K i s q g ^ 2 ∂standardPointLaw d) ≤
      4*((cutoffTime K)^2*(1+8/(d:ℝ))/(d:ℝ)^2)*U K i s q := by
  let μ := (law d).map (probe i s q)
  have hm := (probe_meas (d:=d) i s q).aemeasurable (μ:=law d)
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  have hi : Integrable K.energy μ :=
    (integrable_map_measure K.continuous_energy.aestronglyMeasurable hm).mpr (energy_int K i s q)
  obtain ⟨h1,h2⟩ := truncated_second K hd (cutoff_nonneg K) hs hi
  have he (g : Fin d → ℝ) :
      J K i s q g ^ 2 = 4*(∫ x, truncated K (cutoffTime K) x g ∂μ)^2 := by
    have h : Measurable (fun x => truncated K (cutoffTime K) x g) :=
      by
        simpa only [Function.comp_def,id_eq] using (truncated_measurable K (cutoffTime K)).comp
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
    Integrable (J K i s q) (standardPointLaw d) := by
  have hm : Measurable (J K i s q) := by
    have h : Measurable (fun p : (Fin d → ℝ) × Pair d =>
        K.drop (cutoffTime K) (probe i s q p.2) (rowVector p.1)) :=
      by
        simpa only [Function.comp_def] using (K.drop_continuous (cutoffTime K)).measurable.comp
          (show Measurable (fun p : (Fin d → ℝ) × Pair d => (probe i s q p.2,rowVector p.1))
            from ((probe_meas i s q).comp measurable_snd).prodMk
              (continuous_rowVector.measurable.comp measurable_fst))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := law d)).measurable.const_mul _
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (loss_second K i s q hd hs).1).integrable (by norm_num)

end EllipsoidFitting.CriticalCLT.PilotWidth.Shift
