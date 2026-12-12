import roadmap.ellipsoid_clt_support_directions

/-!
# Conditioning the simultaneous estimate on the initial sample
-/
noncomputable section
open Real Finset MeasureTheory Matrix Filter
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Spectral
open SupportAlignment TighterWindow BlockSampling
open private SupportAlignment.refresh SupportAlignment.refresh_preserving
  SupportAlignment.refreshed_reference from roadmap.ellipsoid_clt_refresh
open private SupportAlignment.proj_value from roadmap.ellipsoid_clt_reference
variable {m d : ℕ}

abbrev Cloud (m d : ℕ) := Fin m → Fin d → ℝ

private theorem countable_all {α β : Type} [MeasurableSpace α] [Countable β]
    {P : α → β → Prop} (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem finite_all {α β : Type} [MeasurableSpace α]
    {P : α → β → Prop} (s : Finset β) (h : ∀ i, MeasurableSet {x | P x i}) :
    MeasurableSet {x | ∀ i ∈ s, P x i} := by
  have hm := countable_all (P := fun x (i : ↥s) => P x i) (fun i => h i)
  exact hm.congr (Set.ext fun x =>
    ⟨fun h' i hi => h' ⟨i,hi⟩,fun h' i => h' i i.property⟩)

private theorem finite_labels {α : Type} [MeasurableSpace α] {P : α → (Fin m → ℝ) → Prop}
    (s : Finset ℝ) (h : ∀ b, MeasurableSet {x | P x b}) :
    MeasurableSet {x | ∀ b, (∀ i, b i ∈ s) → P x b} := by
  have hm := countable_all (P := fun x (b : Fin m → ↥s) => P x (fun i => (b i).val))
    (fun b => h _)
  exact hm.congr (Set.ext fun x =>
    ⟨fun h' b hb => h' (fun i => ⟨b i,hb i⟩),fun h' b => h' _ (fun i => (b i).property)⟩)

private theorem fixed_guard {α : Type} [MeasurableSpace α] {P : Prop} {Q : α → Prop}
    (h : MeasurableSet {x | Q x}) : MeasurableSet {x | P → Q x} := by
  by_cases hp : P
  · simpa [hp] using h
  · simp [hp]

theorem measurable_uniform (s : Finset (Fin m)) (t : ℝ) (N : ℕ) (B : Finset ℝ) :
    MeasurableSet {v : Cloud m d | UniformGain (directions v) s t N B v} := by
  unfold UniformGain
  apply finite_all
  intro w
  apply finite_all
  intro z
  apply fixed_guard
  apply fixed_guard
  apply finite_labels
  intro b
  have hm := measurable_design_integral (d:=d) (binMean b w) (1-4/(d:ℝ))
  have hn := (measurable_design (d:=d) (w+z) (1-4/(d:ℝ))).comp
    (measurable_id.prodMk measurable_id)
  simp only [Function.comp_def,id_eq] at hn
  exact measurableSet_le ((hm.sub_const _).sub_const _) hn

private theorem refresh_dirs (v y : Cloud m d) :
    directions (SupportAlignment.refresh (v,y)) = directions v := by
  have he (X : Mat d) : InSectionCone (SupportAlignment.refresh (v,y)) (pilotCount d m) X ↔
      InSectionCone v (pilotCount d m) X := by
    unfold InSectionCone
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
    by_cases hi : i.val < pilotCount d m
    · simp [SupportAlignment.refresh,block,hi.not_ge]
    · simp [hi]
  simp only [directions,he,SupportAlignment.refreshed_reference]

private theorem refresh_sample (v y : Cloud m d) (w : Fin m → ℝ)
    (hw : ∀ i ∉ block d m, w i = 0) (c : ℝ) :
    sampleMatrix w c (SupportAlignment.refresh (v,y)) = sampleMatrix w c y := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ block d m
  · simp [SupportAlignment.refresh,hi]
  · simp [hw i hi]

theorem fresh_uniform (v y : Cloud m d) {t : ℝ} {N : ℕ} {B : Finset ℝ}
    (h : UniformGain (directions v) (block d m) t N B y) :
    UniformGain (directions (SupportAlignment.refresh (v,y))) (block d m) t N B
      (SupportAlignment.refresh (v,y)) := by
  rw [refresh_dirs]
  intro w hw z hz ha hb b hc
  have h0 (i) (hi : i ∉ block d m) : (w+z) i = 0 := by
    rw [Pi.add_apply,(mem_gridPoints.mp hw).2 i hi,(mem_gridPoints.mp hz).2 i hi,add_zero]
  rw [refresh_sample v y _ h0]
  exact h w hw z hz ha hb b hc

theorem fresh_dimension (v y : Cloud m d) :
    pilotDimension (SupportAlignment.refresh (v,y)) = pilotDimension v := by
  have he (H : Mat d) : pilotEnergy (SupportAlignment.refresh (v,y)) H = pilotEnergy v H :=
    SupportAlignment.proj_value (l := pilotCount d m)
      (fun i hi => by simp [SupportAlignment.refresh,block,hi.not_ge]) H
  simp only [pilotDimension, he]

def uniformBad (d m : ℕ) (ε : ℝ) :=
  {v : Cloud m d | v ∈ pilotSurplus d m ε ∧
    ¬ UniformGain (directions v) (block d m) (fine d) (d^10) (labels d) v}

def wide (d m : ℕ) : Set (Cloud m d) :=
  {v | ¬ ∀ X Y, InSectionCone v (pilotCount d m) X → InSectionCone v (pilotCount d m) Y →
    ‖ofMat X‖ = 1 → ‖ofMat Y‖ = 1 → ‖ofMat X - ofMat Y‖ ≤ Offset.diam d}

attribute [local irreducible] Offset.diam in
theorem wide_rate {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real (wide d (n d))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ (Offset.sections_diameter hn)
  filter_upwards with d
  refine measureReal_mono ?_
  intro v hv
  by_contra hb
  exact hv (fun X Y hx hy hu hw => le_of_not_gt (fun h => hb ⟨_,le_rfl,X,Y,hx,hy,hu,hw,h⟩))

private theorem uniform_conditional (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ T : Set (MatE d), 0 ∈ T → (∀ x ∈ T, ‖x‖ ≤ Offset.diam d) →
      (pilotLawMeasure d m).real {v | ¬ UniformGain T (block d m) (fine d) (d^10) (labels d) v} ≤ 1/(d:ℝ))
    (v : Cloud m d) (hv : v ∉ wide d m) :
    (pilotLawMeasure d m).real {y | SupportAlignment.refresh (v,y) ∈ uniformBad d m ε} ≤ 1/(d:ℝ) := by
  by_cases hp : 0 < pilotDimension v
  · refine le_trans (measureReal_mono ?_) (h _ (zero_directions v) (directions_diameter hp (not_not.mp hv)))
    exact fun y hy h' => hy.2 (fresh_uniform v y h')
  have h0 : {y | SupportAlignment.refresh (v,y) ∈ uniformBad d m ε} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨hy,_⟩
    apply hp
    rw [← fresh_dimension v y]
    exact lt_of_lt_of_le (by positivity : 0 < (lastBlockSize d:ℝ) + ε * d) hy
  rw [h0,measureReal_empty]
  positivity

theorem uniform_budget (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ T : Set (MatE d), 0 ∈ T → (∀ x ∈ T, ‖x‖ ≤ Offset.diam d) →
      (pilotLawMeasure d m).real {v | ¬ UniformGain T (block d m) (fine d) (d^10) (labels d) v} ≤ 1/(d:ℝ)) :
    (pilotLawMeasure d m).real (uniformBad d m ε) ≤
      (pilotLawMeasure d m).real (wide d m) + 1/(d:ℝ) := by
  let μ := pilotLawMeasure d m
  let E := SupportAlignment.refresh ⁻¹' uniformBad d m ε
  let W := toMeasurable μ (wide d m)
  have hW : MeasurableSet W := measurableSet_toMeasurable _ _
  have he : MeasurableSet (uniformBad d m ε) := (measurableSet_pilotSurplus d m ε).inter
    (measurable_uniform _ _ _ _).compl
  have hE : MeasurableSet E := he.preimage (SupportAlignment.refresh_preserving d m).measurable
  rw [← (SupportAlignment.refresh_preserving d m).measureReal_preimage he.nullMeasurableSet]
  change (μ.prod μ).real E ≤ μ.real (wide d m) + _
  have hi : Integrable (E.indicator (1 : Cloud m d × Cloud m d → ℝ)) (μ.prod μ) :=
    (integrable_const _).indicator hE
  have hj : Integrable (W.indicator (1 : Cloud m d → ℝ)) μ := (integrable_const _).indicator hW
  rw [← integral_indicator_one hE, integral_prod _ hi]
  refine le_trans (integral_mono hi.integral_prod_left (hj.add (integrable_const (1/(d:ℝ)))) ?_) ?_
  · intro v
    have hh : (∫ y, E.indicator 1 (v,y) ∂μ) = μ.real (Prod.mk v ⁻¹' E) :=
      integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))
    apply hh.le.trans
    rw [Pi.add_apply]
    by_cases hv : v ∈ W
    · rw [Set.indicator_of_mem hv,Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    · rw [Set.indicator_of_notMem hv,zero_add]
      exact uniform_conditional hd hε h v (fun hv' => hv (subset_toMeasurable μ _ hv'))
  · rw [integral_add' hj (integrable_const _),integral_indicator_one hW,integral_const,probReal_univ,
      one_smul]
    simp [W,Measure.real]

open private Separator.block_card from roadmap.ellipsoid_clt_separator_budget

lemma n_le_sq {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∀ᶠ d in atTop, n d ≤ d^2 := by
  filter_upwards [hn.eventually_interior] with d hd
  have h := hd.2.2
  have h1 : d ≤ d^2 := Nat.le_self_pow (by decide) d
  rw [mul_add,mul_one,← sq] at h
  omega

theorem uniform_rate {n : ℕ → ℕ} {α ε : ℝ} (hn : CriticalScale n α)
    (hu : UniformGainEstimate) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real (uniformBad d (n d) ε)) atTop (𝓝 0) := by
  have hlim := (wide_rate hn).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hlim
  filter_upwards [hu,n_le_sq hn,hn.eventually_lastBlockSize_le,
    scales (C:=1) zero_lt_one hε,(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2] with d he hm hr hc hp
  refine uniform_budget hc.dim hε ?_
  intro T hz ht
  exact he hm (block d (n d)) (Separator.block_card hc.count hr)
    T hz ht _ _ le_rfl _ (labels_card hp)

end EllipsoidFitting.CriticalCLT.Spectral
