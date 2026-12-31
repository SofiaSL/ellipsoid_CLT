import Ellipsoid.CLT.covariance_cut
import Ellipsoid.CLT.level_average

/-! # A weighted ray transform for a loss paired with an old energy

Split the old energy along each oriented ray. Translate only the part
evaluated at the shifted probe. The difference of energies stays on
the original ray. The final error is supported on missed rays.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.CovarianceCut
open TighterWindow

variable {d : ℕ} {c T : ℝ}

/-! ## The three terms of the pairing -/

/-- Both translated signs averaged over the row and integrated up to T. -/
def rayJ (a : ℝ) (K : SectionCone (MatE d)) (T : ℝ) (x : MatE d) :=
  ∫ t in Ioc 0 T, Level.pairedPart a K x t

def shiftedPair (c a T : ℝ) (K M : SectionCone (MatE d)) :=
  ∫ z, (2 * rayJ a K T z.1) * (M.energy (mix c z) - M.dimension) ∂probes d

/-- Keep the difference on the original ray. The factor 1/d is already
included in the row vector.
Paper: Companion Lemma 8.2. -/
def rayDifference (c a : ℝ) (K M : SectionCone (MatE d)) (p : Joint d) (σ t : ℝ) :=
  Level.rise a K p.1 σ (p.2.1 - (σ*t) • Level.rowVector a p.1) *
    (M.energy (mix c p.2) - M.energy (mix c p.2 - (σ*c*t) • Level.rowVector a p.1))

def originalPair (c a T : ℝ) (K M : SectionCone (MatE d)) :=
  2 * ∫ p, (∫ t in Ioc 0 T, rayDifference c a K M p 1 t + rayDifference c a K M p (-1) t)
    ∂jointLaw d

def missedPair (c a T : ℝ) (K M : SectionCone (MatE d)) :=
  ∫ p, (leftLoss a K p - 2 * K.drop T p.2.1 (Level.rowVector a p.1)) *
    (M.energy (mix c p.2) - M.dimension) ∂jointLaw d

/-! ## Translating a single factor in a product of measures -/

section Translation

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]

private def Replace (μ : Measure α) (F G : α → ℝ) : Prop :=
  Integrable F μ → Integrable G μ ∧ (∫ x, F x ∂μ) = (∫ x, G x ∂μ) ∧
    (∫ x, ‖F x‖ ∂μ) = (∫ x, ‖G x‖ ∂μ)

private lemma replace_left {F G : α × β → ℝ} (hg : Measurable G)
    (h : ∀ y, Replace μ (fun x => F (x,y)) (fun x => G (x,y))) :
    Replace (μ.prod ν) F G := by
  intro hf
  have hh := hf.prod_left_ae.mono fun y hy => h y hy
  have he : (fun y => ∫ x, ‖F (x,y)‖ ∂μ) =ᵐ[ν] (fun y => ∫ x, ‖G (x,y)‖ ∂μ) :=
    hh.mono fun _ hy => hy.2.2
  have hi := (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    ⟨hh.mono fun _ hy => hy.1, hf.norm.integral_prod_right.congr he⟩
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_prod_symm _ hf, integral_prod_symm _ hi]
    exact integral_congr_ae (hh.mono fun _ hy => hy.2.1)
  rw [integral_prod_symm _ hf.norm, integral_prod_symm _ hi.norm]
  exact integral_congr_ae he

private lemma replace_right {F G : α × β → ℝ} (hg : Measurable G)
    (h : ∀ x, Replace ν (fun y => F (x,y)) (fun y => G (x,y))) :
    Replace (μ.prod ν) F G := by
  intro hf
  have hh := hf.prod_right_ae.mono fun x hx => h x hx
  have he : (fun x => ∫ y, ‖F (x,y)‖ ∂ν) =ᵐ[μ] (fun x => ∫ y, ‖G (x,y)‖ ∂ν) :=
    hh.mono fun _ hx => hx.2.2
  have hi := (integrable_prod_iff hg.aestronglyMeasurable).mpr
    ⟨hh.mono fun _ hx => hx.1, hf.norm.integral_prod_left.congr he⟩
  refine ⟨hi, ?_, ?_⟩
  · rw [integral_prod _ hf, integral_prod _ hi]
    exact integral_congr_ae (hh.mono fun _ hx => hx.2.1)
  rw [integral_prod _ hf.norm, integral_prod _ hi.norm]
  exact integral_congr_ae he

private lemma replace_probe (a t : ℝ) (g : Fin d → ℝ) {f : MatE d → ℝ} (hf : Measurable f) :
    Replace (stdGaussian (MatE d)) (fun x => f (x-t • Level.rowVector a g))
      (fun x => Level.weight a t g x * f x) := by
  intro hi
  have hw : Integrable (Level.weight a t g) (stdGaussian (MatE d)) :=
    (Level.weight_L2 a g t).integrable one_le_two
  have hm : Measurable (Level.weight a t g) := by unfold Level.weight; fun_prop
  have hp (x) : 0 ≤ Level.weight a t g x := (Real.exp_pos _).le
  have ht := Level.probe_translate a t g (hf.norm.add_const 1)
  rw [integral_add hi.norm (integrable_const _), integral_const, probReal_univ, one_smul] at ht
  have hj := Integrable.of_integral_ne_zero
    (ht.symm.trans_ne (by exact ne_of_gt (add_pos_of_nonneg_of_pos
      (integral_nonneg fun _ => norm_nonneg _) one_pos)))
  refine ⟨hj.mono' (hm.mul hf).aestronglyMeasurable (.of_forall fun x => ?_),
    Level.probe_translate a t g hf, ?_⟩
  · rw [norm_mul, Real.norm_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (hp x)
  simp only [norm_mul, Real.norm_of_nonneg (hp _)]
  exact Level.probe_translate a t g hf.norm

end Translation

/-! ## Absolute integrability up to a deterministic cutoff -/

private abbrev rayLaw (d : ℕ) (T : ℝ) :=
  (jointLaw d).prod (volume.restrict (Ioc 0 T))

private def old (c : ℝ) (M : SectionCone (MatE d)) (z : Probe d) :=
  M.energy (mix c z) - M.dimension

private def along (a σ : ℝ) (p : Joint d × ℝ) : Probe d :=
  (p.1.2.1 - (σ*p.2) • Level.rowVector a p.1.1, p.1.2.2)

private def velocity (a : ℝ) (K : SectionCone (MatE d)) (σ : ℝ) (p : Joint d × ℝ) :=
  Level.rise a K p.1.1 σ (along a σ p).1

private def moving (c a : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) (p : Joint d × ℝ) :=
  velocity a K σ p * old c M (along a σ p)

private def translated (c a : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) (p : Joint d × ℝ) :=
  Level.weight a (σ*p.2) p.1.1 p.1.2.1 *
    (Level.rise a K p.1.1 σ p.1.2.1 * old c M p.1.2)

private def static (c a : ℝ) (K M : SectionCone (MatE d)) (p : Joint d × ℝ) :=
  Level.speed a K p.1.1 p.1.2.1 p.2 * old c M p.1.2

open private norm_sq_lp first_preserving from Ellipsoid.CLT.covariance_cut

private lemma row_integrable (a : ℝ) :
    Integrable (fun g => ‖Level.rowVector a g‖^2) (standardPointLaw d) := by
  have h : MemLp radiusSq 2 (standardPointLaw d) := by
    refine memLp_finsetSum Finset.univ (f := fun i (g : Fin d → ℝ) => g i ^ 2) fun i _ => ?_
    have hq : MemLp (fun r : ℝ => r^2) 2 (gaussianReal 0 1) := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
      simp only [← pow_mul, show 2*2 = (4:ℕ) by decide]
      simpa only [id_eq, Real.norm_eq_abs, Even.pow_abs (by decide : Even (4:ℕ))] using
        (IsGaussian.memLp_id (gaussianReal 0 1) 4 (by norm_num)).integrable_norm_pow
          (p := 4) (by norm_num)
    exact hq.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  simp only [Level.rowVector, norm_sq_ofMat, Level.row_sq]
  exact ((h.integrable_sq.sub' ((h.integrable one_le_two).const_mul _)).fun_add
    (integrable_const _)).div_const _

private lemma old_continuous (c : ℝ) (M : SectionCone (MatE d)) : Continuous (old c M) := by
  have h := M.continuous_energy
  unfold old mix
  fun_prop

private lemma old_lp (hc : c ∈ Icc (0:ℝ) 1) (M : SectionCone (MatE d)) :
    MemLp (old c M) 2 (probes d) :=
  ((energy_lp M).comp_measurePreserving (mix_preserving hc)).sub (memLp_const _)

private lemma velocity_sum (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d × ℝ) :
    velocity a K 1 p + velocity a K (-1) p = Level.speed a K p.1.1 p.1.2.1 p.2 := by
  simp [velocity, along, Level.speed, Level.rise, SectionCone.ray]

private lemma speed_time (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d) (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, Level.speed a K p.1 p.2.1 t) = K.drop T p.2.1 (Level.rowVector a p.1) := by
  rw [K.drop_integral hT]
  exact integral_add ((K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((K.continuous_ray _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma speed_nonneg (a : ℝ) (K : SectionCone (MatE d)) (p : Joint d × ℝ) :
    0 ≤ Level.speed a K p.1.1 p.1.2.1 p.2 :=
  add_nonneg (K.ray_nonneg _ _ _ _) (K.ray_nonneg _ _ _ _)

private lemma speed_bound (a : ℝ) (K : SectionCone (MatE d)) (hT : 0 ≤ T)
    {B : Joint d → ℝ} (hm : Continuous B)
    (hi : Integrable (fun p => ‖p.2.1‖^2 * B p) (jointLaw d)) (hn : ∀ p, 0 ≤ B p) :
    Integrable (fun p : Joint d × ℝ => Level.speed a K p.1.1 p.1.2.1 p.2 * B p.1)
      (rayLaw d T) := by
  let F := fun p : Joint d × ℝ => Level.speed a K p.1.1 p.1.2.1 p.2 * B p.1
  have hc : Continuous F := by
    have hk := K.continuous_proj
    have hr := Level.continuous_rowVector (d := d) a
    simp only [F, Level.speed, SectionCone.ray, neg_zero, zero_mul, Real.exp_zero, one_mul]
    fun_prop
  have ht (p : Joint d) : IntegrableOn (fun t => F (p,t)) (Ioc 0 T) :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨.of_forall ht, ?_⟩
  have hp (p : Joint d × ℝ) : 0 ≤ F p := mul_nonneg (speed_nonneg a K p) (hn p.1)
  simp_rw [Real.norm_of_nonneg (hp _)]
  simp only [F, integral_mul_const, speed_time a K _ hT]
  have hm' : Continuous (fun p : Joint d => K.drop T p.2.1 (Level.rowVector a p.1) * B p) :=
    ((K.drop_continuous T).comp ((continuous_fst.comp continuous_snd).prodMk
      ((Level.continuous_rowVector a).comp continuous_fst))).mul hm
  refine hi.mono_nonneg hm'.aestronglyMeasurable
    (.of_forall fun p => mul_nonneg (K.drop_bounds hT _ _).1 (hn p)) (.of_forall fun p => ?_)
  apply mul_le_mul_of_nonneg_right _ (hn p)
  linarith only [K.drop_le_full hT p.2.1 (Level.rowVector a p.1),
    (K.cut (Level.rowVector a p.1)).energy_nonneg p.2.1, K.energy_le p.2.1, sq_nonneg ‖p.2.1‖]

private lemma static_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) : Integrable (static c a K M) (rayLaw d T) := by
  have hi : Integrable (fun p : Joint d => ‖p.2.1‖^2 * ‖old c M p.2‖) (jointLaw d) :=
    ((norm_sq_lp.comp_fst _).integrable_mul (old_lp hc M).norm).comp_snd _
  have hm : Continuous (fun p : Joint d => ‖old c M p.2‖) :=
    ((old_continuous c M).comp continuous_snd).norm
  have hs := speed_bound a K hT hm hi (fun _ => norm_nonneg _)
  have hk := K.continuous_proj
  have hr := Level.continuous_rowVector (d := d) a
  have ho := old_continuous c M
  have hf : Continuous (static c a K M) := by
    unfold static
    simp only [Level.speed, SectionCone.ray, neg_zero, zero_mul, Real.exp_zero, one_mul]
    fun_prop
  refine hs.mono' hf.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [static, norm_mul, Real.norm_of_nonneg (speed_nonneg a K p)]

private def envelope (c a T : ℝ) (M : SectionCone (MatE d)) (p : Joint d) :=
  (2 * ‖mix c p.2‖^2 + |M.dimension|) + 2 * (c*T)^2 * ‖Level.rowVector a p.1‖^2

private lemma envelope_int (hc : c ∈ Icc (0:ℝ) 1) (a T : ℝ) (M : SectionCone (MatE d)) :
    Integrable (fun p : Joint d => ‖p.2.1‖^2 * envelope c a T M p) (jointLaw d) := by
  have hm : MemLp (fun z => 2 * ‖mix c z‖^2 + |M.dimension|) 2 (probes d) :=
    ((norm_sq_lp.comp_measurePreserving (mix_preserving hc)).const_mul _).add (memLp_const _)
  have hi := ((norm_sq_lp.comp_fst _).integrable_mul hm).comp_snd (standardPointLaw d)
  have hj := ((row_integrable (d := d) a).const_mul (2 * (c*T)^2)).mul_prod
    ((integrable_norm_sq_matE (d := d)).comp_fst (stdGaussian (MatE d)))
  simp only [envelope, mul_add (‖_‖^2) (_ + _) _]
  refine hi.fun_add ?_
  simpa only [mul_comm (2 * (c*T)^2 * _)] using hj

private lemma mix_along (c a σ : ℝ) (p : Joint d × ℝ) :
    mix c (along a σ p) = mix c p.1.2 - (σ*c*p.2) • Level.rowVector a p.1.1 := by
  simp only [mix, along, smul_sub, smul_smul]
  rw [show c * (σ*p.2) = σ*c*p.2 by ring]
  abel

private lemma envelope_bound (c a : ℝ) (M : SectionCone (MatE d))
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (p : Joint d × ℝ) (ht : p.2 ∈ Ioc 0 T) :
    ‖old c M (along a σ p)‖ ≤ envelope c a T M p.1 := by
  rw [old, mix_along]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (M.energy_nonneg _), Real.norm_eq_abs]
  refine le_trans (add_le_add (M.energy_le _) le_rfl) ?_
  have hu : ‖(σ*c*p.2) • Level.rowVector a p.1.1‖^2 ≤
      (c*T)^2 * ‖Level.rowVector a p.1.1‖^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hb := pow_le_pow_left₀ ht.1.le ht.2 2
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, neg_sq, mul_pow] <;>
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (mix c p.1.2)
    ((σ*c*p.2) • Level.rowVector a p.1.1)) 2
  unfold envelope
  nlinarith only [hu, hh,
    sq_nonneg (‖mix c p.1.2‖ - ‖(σ*c*p.2) • Level.rowVector a p.1.1‖)]

private lemma moving_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    Integrable (moving c a K M σ) (rayLaw d T) := by
  have hk := K.continuous_proj
  have hr := Level.continuous_rowVector (d := d) a
  have ho := old_continuous c M
  have hm : Continuous (envelope c a T M) := by unfold envelope mix; fun_prop
  have hi := speed_bound a K hT hm (envelope_int hc a T M) (fun p => by unfold envelope; positivity)
  have hf : Continuous (moving c a K M σ) := by
    unfold moving velocity Level.rise along
    fun_prop
  refine hi.mono' hf.aestronglyMeasurable ?_
  filter_upwards [((measurePreserving_snd (μ := jointLaw d)
    (ν := volume.restrict (Ioc 0 T))).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioc))] with p ht
  have hv (s : ℝ) : 0 ≤ velocity a K s p := le_max_right _ _
  rw [moving, norm_mul, Real.norm_of_nonneg (hv σ)]
  refine mul_le_mul ?_ (envelope_bound c a M hs p ht) (norm_nonneg _) (speed_nonneg a K p)
  rw [← velocity_sum]
  rcases hs with rfl | rfl
  · exact le_add_of_nonneg_right (hv _)
  exact le_add_of_nonneg_left (hv _)

/-! ## Shift the centered term, keeping the second independent probe fixed -/

private lemma replace_moving (c a T : ℝ) (K M : SectionCone (MatE d)) (σ : ℝ) :
    Replace (rayLaw d T) (moving c a K M σ) (translated c a K M σ) := by
  have hk := K.continuous_proj
  have hr := Level.continuous_rowVector (d := d) a
  have ho := old_continuous c M
  have hm : Measurable (translated c a K M σ) := by
    unfold translated Level.rise Level.weight
    fun_prop
  refine replace_left hm fun t => ?_
  refine replace_right (hm.comp (measurable_id.prodMk measurable_const)) fun g => ?_
  refine replace_left (hm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
    fun y => ?_
  exact replace_probe a (σ*t) g (f := fun x => Level.rise a K g σ x * old c M (x,y))
    (((Level.rise_continuous a K g σ).mul
      (ho.comp (continuous_id.prodMk continuous_const))).measurable)

private def combined (c a : ℝ) (K M : SectionCone (MatE d)) (p : Joint d × ℝ) :=
  Level.translatedSpeed a K p.1.1 p.1.2.1 p.2 * old c M p.1.2

private lemma combined_eq (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    Integrable (combined c a K M) (rayLaw d T) ∧
      (∫ p, combined c a K M p ∂rayLaw d T) =
      (∫ p, moving c a K M 1 p ∂rayLaw d T) + ∫ p, moving c a K M (-1) p ∂rayLaw d T := by
  have he : combined c a K M = fun p => translated c a K M 1 p + translated c a K M (-1) p := by
    ext p
    simp only [combined, translated, Level.translatedSpeed, add_mul, one_mul, neg_one_mul, mul_assoc]
  obtain ⟨h₁, e₁, _⟩ := replace_moving c a T K M 1 (moving_integrable hc a K M hT (.inl rfl))
  obtain ⟨h₂, e₂, _⟩ := replace_moving c a T K M (-1) (moving_integrable hc a K M hT (.inr rfl))
  rw [he, e₁, e₂]
  exact ⟨h₁.fun_add h₂, integral_add h₁ h₂⟩

private lemma shift_eq (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    Integrable (fun z => rayJ a K T z.1 * old c M z) (probes d) ∧
      (∫ p, combined c a K M p ∂rayLaw d T) =
        (∫ z, rayJ a K T z.1 * old c M z ∂probes d) := by
  let ν := volume.restrict (Ioc 0 T)
  let f := fun p : (Fin d → ℝ) × (Probe d × ℝ) => combined c a K M ((p.1,p.2.1),p.2.2)
  have hm := measurePreserving_prodAssoc (standardPointLaw d) (probes d) ν
  have hi : Integrable f ((standardPointLaw d).prod ((probes d).prod ν)) :=
    hm.symm.integrable_comp_of_integrable (combined_eq hc a K M hT).1
  have hs : MeasurePreserving (fun p : Probe d × ℝ => (p.1.1,p.2))
      ((probes d).prod ν) (Level.probeTime d T) :=
    (first_preserving (d := d)).prod (MeasurePreserving.id ν)
  let b := fun p : Probe d × ℝ => Level.pairedPart a K p.1.1 p.2 * old c M p.1
  have he : (fun p => ∫ g, f (g,p) ∂standardPointLaw d) =ᵐ[(probes d).prod ν] b := by
    filter_upwards [hs.quasiMeasurePreserving.ae (Level.pairedPart_ae a K hT)] with p hp
    dsimp only [b, f, combined]
    rw [integral_mul_const, hp]
  have hb := hi.integral_prod_right.congr he
  have hj (z : Probe d) : (∫ t, b (z,t) ∂ν) = rayJ a K T z.1 * old c M z :=
    by simp only [b, integral_mul_const]; rfl
  refine ⟨hb.integral_prod_left.congr (.of_forall hj), ?_⟩
  have hh : (∫ p, combined c a K M p ∂rayLaw d T) =
      (∫ p, f p ∂(standardPointLaw d).prod ((probes d).prod ν)) :=
    hm.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding f
  rw [hh, integral_prod_symm _ hi, integral_congr_ae he, integral_prod _ hb]
  exact integral_congr_ae (.of_forall hj)

theorem shiftedPair_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    Integrable (fun z => (2 * rayJ a K T z.1) * (M.energy (mix c z) - M.dimension)) (probes d) := by
  simp only [mul_assoc]
  exact (shift_eq hc a K M hT).1.const_mul 2

/-! ## Recombining the two signs -/

private def differenceSum (c a : ℝ) (K M : SectionCone (MatE d)) (p : Joint d × ℝ) :=
  rayDifference c a K M p.1 1 p.2 + rayDifference c a K M p.1 (-1) p.2

private lemma difference_eq (c a : ℝ) (K M : SectionCone (MatE d)) :
    differenceSum c a K M = fun p => static c a K M p -
      (moving c a K M 1 p + moving c a K M (-1) p) := by
  funext p
  rw [static, ← velocity_sum a K p, differenceSum, moving, moving]
  simp only [old, mix_along]
  simp only [rayDifference, velocity, along]
  ring

private lemma difference_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) : Integrable (differenceSum c a K M) (rayLaw d T) := by
  rw [difference_eq]
  exact (static_integrable hc a K M hT).sub' ((moving_integrable hc a K M hT (.inl rfl)).fun_add
    (moving_integrable hc a K M hT (.inr rfl)))

theorem originalPair_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    Integrable (fun p => ∫ t in Ioc 0 T,
      rayDifference c a K M p 1 t + rayDifference c a K M p (-1) t) (jointLaw d) :=
  (difference_integrable hc a K M hT).integral_prod_left

private lemma parts_eq (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    shiftedPair c a T K M + originalPair c a T K M =
      2 * ∫ p, static c a K M p ∂rayLaw d T := by
  have he : originalPair c a T K M =
      2 * ∫ p, differenceSum c a K M p ∂rayLaw d T := by
    rw [integral_prod _ (difference_integrable hc a K M hT)]
    rfl
  have hs : shiftedPair c a T K M = 2 * ∫ p, combined c a K M p ∂rayLaw d T := by
    rw [(shift_eq hc a K M hT).2, shiftedPair, ← integral_const_mul]
    simp only [mul_assoc, old]
  have h₁ := moving_integrable hc a K M hT (.inl (rfl : (1:ℝ) = 1))
  have h₂ := moving_integrable hc a K M hT (.inr (rfl : (-1:ℝ) = -1))
  rw [hs, he, (combined_eq hc a K M hT).2, difference_eq,
    integral_sub (static_integrable hc a K M hT) (h₁.fun_add h₂), integral_add h₁ h₂]
  ring

private lemma static_time (c a : ℝ) (K M : SectionCone (MatE d)) (hT : 0 ≤ T) (p : Joint d) :
    (∫ t in Ioc 0 T, static c a K M (p,t)) =
      K.drop T p.2.1 (Level.rowVector a p.1) * old c M p.2 := by
  simp only [static, integral_mul_const, speed_time a K p hT]

private lemma weightedLoss_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ)
    (K M : SectionCone (MatE d)) :
    Integrable (fun p => leftLoss a K p * old c M p.2) (jointLaw d) := by
  have hx : MemLp (leftLoss a K) 2 (jointLaw d) :=
    (((energy_lp K).comp_measurePreserving first_preserving).comp_snd
      (standardPointLaw d)).sub (cut_lp K a first_preserving)
  exact hx.integrable_mul ((old_lp hc M).comp_snd _)

theorem missedPair_integrable (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    Integrable (fun p => (leftLoss a K p - 2 * K.drop T p.2.1 (Level.rowVector a p.1)) *
      (M.energy (mix c p.2) - M.dimension)) (jointLaw d) := by
  refine ((weightedLoss_integrable hc a K M).sub'
    ((static_integrable hc a K M hT).integral_prod_left.const_mul 2)).congr (.of_forall fun p => ?_)
  dsimp only
  rw [static_time c a K M hT, sub_mul, mul_assoc]
  rfl

lemma missed_eq_zero {a : ℝ} {K : SectionCone (MatE d)} (hT : 0 ≤ T) {p : Joint d}
    (h : ¬ K.escapes T p.2.1 (Level.rowVector a p.1)) :
    leftLoss a K p - 2 * K.drop T p.2.1 (Level.rowVector a p.1) = 0 := by
  rw [K.drop_eq_of_not_escapes hT _ _ h, leftLoss, sub_self]

/-- Exact decomposition at any nonnegative deterministic cutoff, for
both endpoints of the correlation interval as well as its interior.
Paper: Companion Lemma 8.2. -/
theorem mixedLeft_ray (hc : c ∈ Icc (0:ℝ) 1) (a : ℝ) (K M : SectionCone (MatE d))
    (hT : 0 ≤ T) :
    mixedLeft c a K M = shiftedPair c a T K M + originalPair c a T K M +
      missedPair c a T K M := by
  have hi := static_integrable hc a K M hT
  rw [mixedLeft_eq hc, parts_eq hc a K M hT, integral_prod _ hi,
    ← integral_const_mul, missedPair, ← integral_add (hi.integral_prod_left.const_mul 2)
      (missedPair_integrable hc a K M hT)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [static_time c a K M hT, old]
  ring

end EllipsoidFitting.CriticalCLT.CovarianceCut
