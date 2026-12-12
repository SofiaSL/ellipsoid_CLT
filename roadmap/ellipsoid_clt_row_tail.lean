import roadmap.ellipsoid_clt_width_control

/-!
# Tail criterion for the pilot width increments

A truncated line search misses energy only if one of the two slopes
still points downhill at the boundary. The expected energy of this
event controls both the bias and the second moment of the full row
increment. This replaces a fourth-power estimate on the full loss by
a first-moment estimate for the truncated loss and a boundary probability.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter Set Real
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow

/-! ## The boundary criterion -/

namespace SectionCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (K : SectionCone E)

/-- At least one sign of the row has not finished decreasing the energy
when the line search ends.
Paper: Successive sections, Section 4, tail argument before (7). -/
def escapes (T : ℝ) (x a : E) : Prop :=
  0 < ⟪a,K.proj (x-T • a)⟫ ∨ 0 < ⟪-a,K.proj (x-T • (-a))⟫

theorem drop_le_full {T : ℝ} (hT : 0 ≤ T) (x a : E) :
    2*K.drop T x a ≤ K.energy x - (K.cut a).energy x := by
  have he : (K.cut a).energy x ≤
      sInf ((fun t : ℝ => K.energy (x+t • a)) '' Icc (-T) T) := by
    apply le_csInf ((nonempty_Icc.mpr (neg_le_self hT)).image _)
    rintro _ ⟨t,_,rfl⟩
    rw [K.energy_cut]
    exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact K.energy_nonneg _⟩ t
  unfold drop
  linarith

theorem drop_eq_of_not_escapes {T : ℝ} (hT : 0 ≤ T) (x a : E)
    (h : ¬K.escapes T x a) :
    2*K.drop T x a = K.energy x - (K.cut a).energy x := by
  have h1 : ⟪a,K.proj (x+(-T) • a)⟫ ≤ 0 := by
    rw [neg_smul, ← sub_eq_add_neg]
    exact le_of_not_gt (fun h1 => h (Or.inl h1))
  have h2 : 0 ≤ ⟪a,K.proj (x+T • a)⟫ := by
    have h2 : ⟪-a,K.proj (x-T • (-a))⟫ ≤ 0 := le_of_not_gt (fun h2 => h (Or.inr h2))
    rwa [smul_neg, sub_neg_eq_add, inner_neg_left, neg_nonpos] at h2
  let f := fun t : ℝ => K.energy (x+t • a)
  have hi (t : ℝ) (ht : t ∈ Icc (-T) T) : sInf (f '' Icc (-T) T) ≤ f t :=
    csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; exact K.energy_nonneg _⟩ (mem_image_of_mem f ht)
  have hm : sInf (f '' Icc (-T) T) ≤ (K.cut a).energy x := by
    rw [K.energy_cut]
    refine le_ciInf fun t => ?_
    rcases lt_or_ge t (-T) with hlt|hlt
    · refine (hi (-T) (left_mem_Icc.mpr (neg_le_self hT))).trans ?_
      exact sub_nonneg.mp ((mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) h1)
        (sub_nonpos.mpr hlt.le)).trans (K.energy_tangent x a _ _))
    rcases le_or_gt t T with hrt|hrt
    · exact hi t ⟨hlt,hrt⟩
    refine (hi T (right_mem_Icc.mpr (neg_le_self hT))).trans ?_
    exact sub_nonneg.mp ((mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h2)
      (sub_nonneg.mpr hrt.le)).trans (K.energy_tangent x a _ _))
  apply le_antisymm (K.drop_le_full hT x a)
  unfold drop
  unfold f at hm
  linarith

theorem measurableSet_escapes (T : ℝ) {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {X A : Ω → E} (hx : Continuous X) (ha : Continuous A) :
    MeasurableSet {p | K.escapes T (X p) (A p)} := by
  unfold escapes
  rw [ofPred_or]
  have hp := K.continuous_proj
  exact (measurableSet_lt measurable_const
    (show Continuous (fun p => ⟪A p, K.proj (X p - T • A p)⟫) by fun_prop).measurable).union
    (measurableSet_lt measurable_const
      (show Continuous (fun p => ⟪-A p, K.proj (X p - T • (-A p))⟫) by fun_prop).measurable)

end SectionCone

/-! ## Averaging over a Gaussian probe -/

namespace PilotWidth

variable {d m : ℕ} (K : SectionCone (MatE d))

def boundary (T : ℝ) (g : Fin d → ℝ) : Set (MatE d) :=
  {x | K.escapes T x (ofMat (pilotRowDirection g))}

def boundaryCost (T : ℝ) (g : Fin d → ℝ) : ℝ :=
  ∫ x in boundary K T g, K.energy x ∂stdGaussian (MatE d)

def loss (T : ℝ) (g : Fin d → ℝ) :=
  ∫ x, RowVariation.truncated K T x g ∂stdGaussian (MatE d)

private theorem energy_int : Integrable K.energy (stdGaussian (MatE d)) :=
  integrable_norm_sq_matE.mono_nonneg K.continuous_energy.aestronglyMeasurable
    (.of_forall K.energy_nonneg) (.of_forall K.energy_le)

private theorem dim_bound : K.dimension ≤ (d:ℝ)^2 :=
  (integral_mono (energy_int K) integrable_norm_sq_matE K.energy_le).trans_eq integral_norm_sq_matE

private theorem boundary_measurable (T : ℝ) :
    MeasurableSet {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary K T p.1} := by
  have ha : Continuous (fun g : Fin d → ℝ => ofMat (pilotRowDirection g)) := by
    unfold ofMat pilotRowDirection vecMulVec; fun_prop
  have hb : Continuous (fun p : (Fin d → ℝ) × MatE d => ofMat (pilotRowDirection p.1)) :=
    ha.comp continuous_fst
  exact K.measurableSet_escapes T continuous_snd hb

private theorem boundary_meas (T : ℝ) (g : Fin d → ℝ) : MeasurableSet (boundary K T g) :=
  K.measurableSet_escapes T continuous_id (continuous_const (y := ofMat (pilotRowDirection g)))

theorem boundaryCost_integrable (T : ℝ) :
    Integrable (boundaryCost K T) (standardPointLaw d) := by
  let S := {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary K T p.1}
  have he : boundaryCost K T = fun g =>
      ∫ x, S.indicator (fun p => K.energy p.2) (g,x) ∂stdGaussian (MatE d) := by
    funext g
    rw [boundaryCost, ← integral_indicator (boundary_meas K T g)]
    rfl
  have hm : Measurable (S.indicator (fun p => K.energy p.2)) :=
    (K.continuous_energy.measurable.comp measurable_snd).indicator (boundary_measurable K T)
  refine Integrable.of_bound ?_ K.dimension ?_
  · rw [he]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (MatE d))).aestronglyMeasurable
  · refine .of_forall fun g => ?_
    have hn : 0 ≤ boundaryCost K T g := integral_nonneg K.energy_nonneg
    rw [Real.norm_of_nonneg hn]
    exact setIntegral_le_integral (energy_int K) (.of_forall K.energy_nonneg)

theorem loss_bounds {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    0 ≤ loss K T g ∧
    2 * loss K T g ≤ 1-increment K g ∧
    1-increment K g ≤ 2 * loss K T g + boundaryCost K T g ∧
    1-increment K g ≤ (d:ℝ)^2 := by
  let a := ofMat (pilotRowDirection g)
  let μ := stdGaussian (MatE d)
  have hh (x : MatE d) := K.drop_le_full hT x a
  have hm : Continuous (fun x : MatE d => K.drop T x a) := by
    simpa only [Function.comp_def] using (K.drop_continuous T).comp
      (show Continuous (fun x : MatE d => (x,a)) from continuous_id.prodMk continuous_const)
  have hl : Integrable (fun x => K.drop T x a) μ := by
    refine (energy_int K).mono_nonneg hm.aestronglyMeasurable
      (.of_forall fun x => (K.drop_bounds hT x a).1) (.of_forall fun x => ?_)
    linarith [hh x,K.energy_nonneg x,(K.cut a).energy_nonneg x]
  have ht : 1-increment K g = ∫ x, K.energy x - (K.cut a).energy x ∂μ := by
    rw [integral_sub (energy_int K) (energy_int (K.cut a))]
    unfold increment SectionCone.dimension
    unfold a
    ring
  have hB := boundary_meas K T g
  refine ⟨integral_nonneg (fun x => (K.drop_bounds hT x a).1),?_,?_,?_⟩
  · rw [ht, loss, ← integral_const_mul]
    exact integral_mono (hl.const_mul _) ((energy_int K).sub (energy_int (K.cut a))) hh
  · rw [ht, loss, ← integral_const_mul, boundaryCost, ← integral_indicator hB]
    unfold RowVariation.truncated
    rw [
      ← integral_add (hl.const_mul 2) ((energy_int K).indicator hB)]
    refine integral_mono ((energy_int K).sub (energy_int (K.cut a)))
      ((hl.const_mul 2).add ((energy_int K).indicator hB)) fun x => ?_
    by_cases hx : x ∈ boundary K T g
    · rw [indicator_of_mem hx]
      linarith [(K.cut a).energy_nonneg x,(K.drop_bounds hT x a).1]
    rw [indicator_of_notMem hx,add_zero,K.drop_eq_of_not_escapes hT x a hx]
  · have hn : 0 ≤ (K.cut a).dimension := integral_nonneg (K.cut a).energy_nonneg
    change 1-((K.cut a).dimension - K.dimension + 1) ≤ _
    linarith [dim_bound K]

theorem increment_bound {T : ℝ} (hT : 0 ≤ T) (g : Fin d → ℝ) :
    increment K g ^ 2 ≤ 1 + 4*(loss K T g)^2 + 2*(d:ℝ)^2 * boundaryCost K T g := by
  obtain ⟨h0,h1,h2,h3⟩ := loss_bounds K hT g
  have h := mul_le_mul
    (show 1-increment K g - 2*loss K T g ≤ boundaryCost K T g by linarith)
    (show 1-increment K g + 2*loss K T g ≤ 2*(d:ℝ)^2 by linarith)
    (by linarith) (by linarith)
  linarith

open private PilotWidth.increment_memLp from roadmap.ellipsoid_clt_width_stop

/-- Reduction of the full conditional width estimates to the truncated
mean and the expected probe energy at the cutoff event.
Paper: Successive sections, Section 4, (7). -/
theorem momentBounds_of_truncation (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m)
    {a b p : ℝ} (hp : 0 ≤ p) :
    let C := prefixCone v i.val
    let T := p / (Real.sqrt C.dimension / d)
    |1 - 2 * ∫ g, loss C T g ∂standardPointLaw d| ≤ a →
    (∫ g, boundaryCost C T g ∂standardPointLaw d) ≤ b →
    MomentBounds C (a+b) (1 + 4*((1+8/(d:ℝ))*p^2) + 2*(d:ℝ)^2*b) := by
  intro C T hmean htail
  have hT : 0 ≤ T := by unfold T; positivity
  let μ := standardPointLaw d
  have hm : MemLp (increment C) 2 μ := PilotWidth.increment_memLp hd i v
  have hi : Integrable (increment C) μ := hm.integrable (by norm_num)
  have hl2 : Integrable (fun g => loss C T g ^ 2) μ :=
    (RowVariation.truncatedMean_second hd v i.val hT).1
  have hl : Integrable (loss C T) μ := by
    have he : AEStronglyMeasurable (loss C T) μ :=
      ((RowVariation.truncated_measurable C T).stronglyMeasurable.integral_prod_left'
        (μ := stdGaussian (MatE d))).aestronglyMeasurable
    exact ((memLp_two_iff_integrable_sq he).mpr hl2).integrable (by norm_num)
  have hb := boundaryCost_integrable C T
  constructor
  · have ha := integral_mono (hl.const_mul (2:ℝ)) ((integrable_const (1:ℝ)).sub hi)
      (fun g => (loss_bounds C hT g).2.1)
    have hu := integral_mono ((integrable_const (1:ℝ)).sub hi) ((hl.const_mul (2:ℝ)).add hb)
      (fun g => (loss_bounds C hT g).2.2.1)
    simp only [Pi.sub_apply, Pi.add_apply, integral_sub (integrable_const _) hi,
      integral_add (hl.const_mul _) hb, integral_const, integral_const_mul, probReal_univ,
      one_smul] at ha hu
    have hn : 0 ≤ b := le_trans
      (integral_nonneg fun _ => integral_nonneg C.energy_nonneg) htail
    obtain ⟨h1,h2⟩ := abs_le.mp hmean
    unfold μ at ha hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have h := integral_mono hm.integrable_sq
      (((integrable_const (1:ℝ)).fun_add (hl2.const_mul (4:ℝ))).add (hb.const_mul (2*(d:ℝ)^2)))
      (increment_bound C hT)
    simp only [Pi.add_apply, integral_add ((integrable_const _).fun_add (hl2.const_mul _))
      (hb.const_mul _), integral_add (integrable_const _) (hl2.const_mul _), integral_const,
      integral_const_mul, probReal_univ, one_smul] at h
    exact h.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (RowVariation.truncatedMean_cutoff hd v i.val hp) (by norm_num)))
      (mul_le_mul_of_nonneg_left htail (by positivity)))

/-! ## A probability bound on the omitted tail -/

/-- Joint probability that the decreasing ray reaches the cutoff. -/
def escapeProbability (T : ℝ) :=
  ((standardPointLaw d).prod (stdGaussian (MatE d))).real
    {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary K T p.1}

theorem escapeProbability_eq (T : ℝ) :
    escapeProbability K T =
      ∫ g, (stdGaussian (MatE d)).real (boundary K T g) ∂standardPointLaw d := by
  let S := {p : (Fin d → ℝ) × MatE d | p.2 ∈ boundary K T p.1}
  have hs := boundary_measurable K T
  unfold escapeProbability
  have hf : Integrable (S.indicator (1 : (Fin d → ℝ) × MatE d → ℝ))
      ((standardPointLaw d).prod (stdGaussian (MatE d))) := (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hf]
  refine integral_congr_ae (.of_forall fun g => ?_)
  exact integral_indicator_one (μ := stdGaussian (MatE d)) (boundary_meas K T g)

theorem boundaryCost_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (T : ℝ) (g : Fin d → ℝ)
    {R : ℝ} (hR : 0 < R) :
    boundaryCost (prefixCone v l) T g ≤ 3*(d:ℝ)^4/R +
      R*(stdGaussian (MatE d)).real (boundary (prefixCone v l) T g) := by
  let C := prefixCone v l
  let B := boundary C T g
  let S := initialProbe ⁻¹' B
  have hb : MeasurableSet B := boundary_meas C T g
  have hp := initialProbe_preserving d
  have hs : MeasurableSet S := hp.measurable hb
  have hi := (haar_norm_memLp d).integrable_sq.div_const R
  have hj := (integrable_const (μ := rowNoiseLaw d) R).indicator hs
  change (∫ x in B, C.energy x ∂stdGaussian (MatE d)) ≤ _ + R*(stdGaussian (MatE d)).real B
  rw [← integral_indicator hb, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (C.continuous_energy.measurable.indicator hb).aestronglyMeasurable, hp.map_eq]
  have hF := (hp.integrable_comp (C.continuous_energy.measurable.indicator hb).aestronglyMeasurable).mpr
    ((energy_int C).indicator hb)
  refine (integral_mono hF (hi.fun_add hj)
    (fun z => ?_)).trans ?_
  · by_cases hz : z ∈ S
    · change B.indicator C.energy (initialProbe z) ≤ _
      rw [indicator_of_mem hz, indicator_of_mem (show initialProbe z ∈ B from hz)]
      unfold C
      rw [prefixCone_energy]
      refine (prefixEnergy_bounds v l _).2.trans ?_
      let X := frobInner (haarMatrix z) (haarMatrix z)
      change X ≤ X^2/R + R
      rw [← sub_le_iff_le_add, le_div_iff₀ hR]
      nlinarith [sq_nonneg (X-R),sq_nonneg X]
    · change B.indicator C.energy (initialProbe z) ≤ _
      rw [indicator_of_notMem hz, indicator_of_notMem (show initialProbe z ∉ B from hz), add_zero]
      positivity
  · rw [integral_add hi hj,integral_div,integral_indicator_const _ hs,smul_eq_mul,mul_comm _ R]
    unfold S
    rw [hp.measureReal_preimage hb.nullMeasurableSet]
    exact add_le_add (div_le_div_of_nonneg_right (haar_norm_fourth d) hR.le) le_rfl

theorem mean_boundaryCost_bound (v : Fin m → Fin d → ℝ) (l : ℕ) (T : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫ g, boundaryCost (prefixCone v l) T g ∂standardPointLaw d) ≤
      3*(d:ℝ)^4/R + R*escapeProbability (prefixCone v l) T := by
  let C := prefixCone v l
  have hs : Integrable (fun g => (stdGaussian (MatE d)).real (boundary C T g))
      (standardPointLaw d) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun g => ?_)
    · exact ((measurable_measure_prodMk_left (ν := stdGaussian (MatE d))
        (boundary_measurable C T)).ennreal_toReal).aestronglyMeasurable
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have h := integral_mono (boundaryCost_integrable C T)
    ((integrable_const (3*(d:ℝ)^4/R)).fun_add (hs.const_mul R)) (fun g =>
      boundaryCost_bound v l T g hR)
  rw [integral_add (integrable_const _) (hs.const_mul R), integral_const,probReal_univ,
    one_smul, integral_const_mul] at h
  rw [escapeProbability_eq]
  exact h

private theorem tail_arithmetic {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1/x^8) :
    3*x^4 / x^6 + x^6*y ≤ 4/x^2 := by
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (pow_nonneg hx.le 6))).trans
  field_simp
  norm_num

private theorem variance_arithmetic {x p C : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) (hC : 0 < C) :
    1 + 4*((1+8/x)*p^2) + 2*x^2*(4/x^2) ≤ (C+45)*p^2 := by
  have hx' : 0 < x := by linarith
  have h8 : 8/x ≤ 8 := (div_le_iff₀ hx').mpr (by linarith)
  rw [show 2*x^2*(4/x^2) = 8 by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right h8 (sq_nonneg p),one_le_pow₀ (n := 2) hp,
    mul_nonneg hC.le (sq_nonneg p)]

private theorem bias_arithmetic {x p C M : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p)
    (hM : 0 < M) (hMx : M ≤ x^2) :
    C*p^60*x*(1/M) + 4/x^2 ≤ (C+45)*p^60*x*(1/M) := by
  have hx' : 0 < x := by linarith
  have hm : 1/x^2 ≤ 1/M := one_div_le_one_div_of_le hM hMx
  have hy := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 60) hp) hx
  have h := mul_le_mul hy hm (by positivity) (by linarith)
  rw [show 4/x^2 = 4*(1/x^2) by ring]
  linarith [show 0 ≤ 1/x^2 by positivity]

/-- A local first-moment estimate for the truncated loss and a polynomial
probability bound on the endpoint test suffice for the whole width argument.
Paper: Successive sections, Section 4, (7). -/
theorem localMoments_of_truncation {n : ℕ → ℕ} {α C : ℝ} (hm : CriticalScale n α)
    (hC : 0 < C)
    (he : ∀ᶠ d in atTop, ∀ l < pilotCount d (n d), ∀ v : Fin (n d) → Fin d → ℝ,
      |offset l v| ≤ band d →
      let K := prefixCone v l
      let T := Real.log d / (Real.sqrt K.dimension / d)
      |1 - 2 * ∫ g, loss K T g ∂standardPointLaw d| ≤ bias C d (n d) l ∧
      escapeProbability K T ≤ 1 / (d:ℝ)^8) : LocalMoments n := by
  refine ⟨C+45, by positivity, ?_⟩
  filter_upwards [he, eventually_small_sample hm, eventually_ge_atTop (1:ℕ),
    log_atTop.eventually_ge_atTop 1] with d h hd hd' hp
  intro l hl v hv
  have hd₀ : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have hD : 0 < (d:ℝ) := by linarith
  have hi : l < n d := hl.trans_le (Nat.sub_le _ _)
  let K := prefixCone v l
  let T := Real.log d / (Real.sqrt K.dimension / d)
  obtain ⟨hmean,htail⟩ := h l hl v hv
  have hb := (mean_boundaryCost_bound v l T (R := (d:ℝ)^6) (by positivity)).trans
    (tail_arithmetic hD htail)
  obtain ⟨hu,hv'⟩ := momentBounds_of_truncation hd' v ⟨l,hi⟩
    (show 0 ≤ Real.log d by linarith) hmean hb
  refine ⟨hu.trans (bias_arithmetic hd₀ hp ?_ ?_), hv'.trans (variance_arithmetic hd₀ hp hC)⟩
  · exact_mod_cast Nat.sub_pos_of_lt hi
  · exact (show ((n d - l : ℕ):ℝ) ≤ n d by exact_mod_cast Nat.sub_le (n d) l).trans hd.1

end PilotWidth
end EllipsoidFitting.CriticalCLT
