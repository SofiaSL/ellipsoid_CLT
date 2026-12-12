import roadmap.ellipsoid_clt_row_shift

/-!
# Transferring exceptional probabilities to rank-one translations

For bounded row length the expected shifted density is controlled by
the exponential moment of the inner product of two independent fresh
rows. This transfers small exceptional probabilities under the original
Gaussian probe to the translated law without perturbing trace tests.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT
open TighterWindow RowVariation
namespace PilotWidth

variable {d : ℕ}

/-! ## The independent-row exponential moment -/

private theorem outer_inner (g h : Fin d → ℝ) :
    frobInner (vecMulVec g g) (vecMulVec h h) = (g ⬝ᵥ h)^2 := by
  rw [frobInner_eq_sum,dotProduct,sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_apply,vecMulVec_apply]
  ring

private theorem row_inner (g h : Fin d → ℝ) :
    let c := 1-4/(d:ℝ)
    ⟪rowVector g,rowVector h⟫ =
      ((g ⬝ᵥ h)^2-c*radiusSq g-c*radiusSq h+(d:ℝ)*c^2)/(2*d^2) := by
  intro c
  have he (v : Fin d → ℝ) : v ⬝ᵥ v = radiusSq v := by simp [radiusSq,dotProduct,sq]
  rw [rowVector,rowVector,inner_ofMat,toMat_ofMat,pilotRowDirection,pilotRowDirection,
    frobInner_smul_left,frobInner_comm,frobInner_smul_left,← mul_assoc,← sq,inv_pow,
    mul_pow,Real.sq_sqrt (by norm_num),← div_eq_inv_mul]
  congr 1
  rw [frobInner_sub_right,frobInner_comm _ (vecMulVec g g),frobInner_sub_right,
    outer_inner,frobInner_comm _ ((1 - _) • _),frobInner_smul_left,frobInner_one_left,
    trace_vecMulVec,he,frobInner_comm _ ((1 - _) • _),frobInner_smul_left,frobInner_one_left,
    trace_sub,trace_vecMulVec,he,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
  unfold c
  ring

private theorem inner_upper (hd : 4 ≤ (d:ℝ)) (g h : Fin d → ℝ)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    t^2*⟪rowVector g,rowVector h⟫ ≤ 1 + (g ⬝ᵥ h)^2/(8*d) := by
  have hD : 0 < (d:ℝ) := by linarith
  let c := 1-4/(d:ℝ)
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith))
  have hc' : c ≤ 1 := sub_le_self _ (by positivity)
  have hu : ⟪rowVector g,rowVector h⟫ ≤ ((g ⬝ᵥ h)^2 + (d:ℝ))/(2*d^2) := by
    rw [row_inner]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr (v : Fin d → ℝ) : 0 ≤ c*radiusSq v := by unfold radiusSq; positivity
    change (g ⬝ᵥ h)^2-c*radiusSq g-c*radiusSq h+(d:ℝ)*c^2 ≤ _
    linarith only [hr g,hr h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' 2) hD.le]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg t)).trans
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
  field_simp
  linarith

private theorem dot_exp (hd : 0 < (d:ℝ)) (g : Fin d → ℝ) (hg : radiusSq g ≤ 2*d) :
    Integrable (fun h => Real.exp ((g ⬝ᵥ h)^2/(8*d))) (standardPointLaw d) ∧
      (∫ h, Real.exp ((g ⬝ᵥ h)^2/(8*d)) ∂standardPointLaw d) ≤ 2 := by
  let q := radiusSq g
  have hq : 0 ≤ q := by unfold q radiusSq; positivity
  let u := fun h => g ⬝ᵥ h
  let μ := gaussianReal 0 q.toNNReal
  have hu : MeasurePreserving u (standardPointLaw d) μ :=
    ⟨by unfold u dotProduct;fun_prop, Roadmap.gammaN_map_dot d g⟩
  let v := fun x : ℝ => √q*x
  have hv : MeasurePreserving v (gaussianReal 0 1) μ := by
    refine ⟨by unfold v;fun_prop,?_⟩
    unfold v μ
    rw [gaussianReal_map_const_mul]
    simp [Real.sq_sqrt hq]
    congr 1; ext; simp [Real.toNNReal_of_nonneg hq]
  let F := fun x : ℝ => Real.exp (x^2/(8*d))
  have hf : Measurable F := by unfold F;fun_prop
  have hm (x : ℝ) : F (v x) ≤ Real.exp (x^2/4) := by
    unfold F v
    rw [Real.exp_le_exp,mul_pow,Real.sq_sqrt hq,div_le_div_iff₀ (by positivity) (by positivity)]
    change q ≤ _ at hg
    nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg x)]
  have hi : Integrable (F ∘ v) (gaussianReal 0 1) := Roadmap.integrable_exp_quarter.mono_nonneg
    (hf.comp hv.measurable).aestronglyMeasurable (.of_forall fun _ => (Real.exp_pos _).le)
    (.of_forall hm)
  have hj := (hv.integrable_comp hf.aestronglyMeasurable).mp hi
  refine ⟨hu.integrable_comp_of_integrable hj,?_⟩
  have e1 := integral_map hu.measurable.aemeasurable (hf.aestronglyMeasurable (μ := (standardPointLaw d).map u))
  have e2 := integral_map hv.measurable.aemeasurable (hf.aestronglyMeasurable (μ := (gaussianReal 0 1).map v))
  rw [hu.map_eq] at e1
  rw [hv.map_eq] at e2
  refine le_trans (e1.symm.trans e2).le ((integral_mono hi Roadmap.integrable_exp_quarter hm).trans ?_)
  rw [Roadmap.integral_exp_quarter,Real.sqrt_le_iff]
  norm_num

theorem row_overlap_exp (hd : 4 ≤ (d:ℝ)) (g : Fin d → ℝ) (hg : radiusSq g ≤ 2*d)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    Integrable (fun h => Real.exp (t^2*⟪rowVector g,rowVector h⟫)) (standardPointLaw d) ∧
      (∫ h, Real.exp (t^2*⟪rowVector g,rowVector h⟫) ∂standardPointLaw d) ≤ 6 := by
  obtain ⟨hi,hb⟩ := dot_exp (by linarith : 0 < (d:ℝ)) g hg
  have hm (h) : Real.exp (t^2*⟪rowVector g,rowVector h⟫) ≤
      Real.exp 1 * Real.exp ((g ⬝ᵥ h)^2/(8*d)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    exact inner_upper hd g h ht
  have hc := continuous_rowVector (d := d)
  have hj := hi.const_mul (Real.exp 1)
  have hu : Integrable (fun h => Real.exp (t^2*⟪rowVector g,rowVector h⟫)) (standardPointLaw d) :=
    hj.mono_nonneg (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall hm)
  refine ⟨hu,(integral_mono hu hj hm).trans ?_⟩
  rw [integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le, Real.exp_one_lt_d9]

/-! ## Density measured at a translated probe -/

def shiftDensity (t : ℝ) (x : MatE d) := ∫ g, weight t g x ∂standardPointLaw d

theorem shiftDensity_measurable (t : ℝ) : Measurable (shiftDensity (d := d) t) :=
  ((weight_continuous t).stronglyMeasurable.integral_prod_left' (μ := standardPointLaw d)).measurable

theorem shiftDensity_nonneg (t : ℝ) (x : MatE d) : 0 ≤ shiftDensity t x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem weight_shift (g h : Fin d → ℝ) (t : ℝ) (x : MatE d) :
    weight t h (x - t • rowVector g) =
      Real.exp (t^2*⟪rowVector g,rowVector h⟫) * weight t h x := by
  rw [weight,weight,inner_sub_right,real_inner_smul_right,real_inner_comm (rowVector g),
    ← Real.exp_add]
  congr 1
  ring

private theorem weight_shift_mean (g h : Fin d → ℝ) (t : ℝ) :
    (∫ x, weight t h (x - t • rowVector g) ∂stdGaussian (MatE d)) =
      Real.exp (t^2*⟪rowVector g,rowVector h⟫) := by
  simp_rw [weight_shift]
  rw [integral_const_mul,weight_normalized,mul_one]

theorem shiftDensity_mean (hd : 4 ≤ (d:ℝ)) (g : Fin d → ℝ) (hg : radiusSq g ≤ 2*d)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    Integrable (fun x => shiftDensity t (x - t • rowVector g)) (stdGaussian (MatE d)) ∧
      (∫ x, shiftDensity t (x - t • rowVector g) ∂stdGaussian (MatE d)) ≤ 6 := by
  obtain ⟨hi,hb⟩ := row_overlap_exp hd g hg ht
  let F := fun p : ProbePair d => weight t p.1 (p.2 - t • rowVector g)
  have hm : Continuous F := by
    have hc := continuous_rowVector (d := d)
    unfold F weight
    fun_prop
  have hn (p) : 0 ≤ F p := (Real.exp_pos _).le
  have hu : Integrable F (pairLaw d) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun h =>
      Integrable.of_integral_ne_zero (show (∫ x, F (h,x) ∂stdGaussian (MatE d)) ≠ 0 from
        (weight_shift_mean g h t).trans_ne (Real.exp_pos _).ne'),?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    unfold F
    simp_rw [weight_shift_mean]
    exact hi
  refine ⟨hu.integral_prod_right,?_⟩
  change (∫ x, ∫ h, F (h,x) ∂standardPointLaw d ∂stdGaussian (MatE d)) ≤ 6
  rw [← integral_prod_symm _ hu,integral_prod _ hu]
  unfold F
  simp_rw [weight_shift_mean]
  exact hb

/-! ## Controlling a translated exceptional event -/

private theorem density_low {D : Set (MatE d)} (hD : MeasurableSet D) (t : ℝ)
    {L : ℝ} (hL : 0 < L) :
    (pairLaw d).real {p | shift t p ∉ D ∧ shiftDensity t (shift t p) < L} ≤
      L*(stdGaussian (MatE d)).real Dᶜ := by
  let S := {p : ProbePair d | p.2 ∉ D ∧ shiftDensity t p.2 < L}
  have hs : MeasurableSet S := measurable_snd
    (hD.compl.inter (measurableSet_lt (shiftDensity_measurable t) measurable_const))
  have h := (weight_integrable t (d := d)).indicator hs
  have hi := (integrable_const (μ := stdGaussian (MatE d)) L).indicator hD.compl
  change (pairLaw d).real (shiftedPair t ⁻¹' S) ≤ _
  rw [probability_translate t _ hs]
  refine (integral_mono h.integral_prod_right hi ?_).trans_eq ?_
  · intro x
    by_cases hx : x ∉ D ∧ shiftDensity t x < L
    · have hm (g : Fin d → ℝ) : (g,x) ∈ S := hx
      simp only [indicator_of_mem (hm _),indicator_of_mem (show x ∈ Dᶜ from hx.1)]
      exact hx.2.le
    have hm (g : Fin d → ℝ) : (g,x) ∉ S := hx
    simp only [indicator_of_notMem (hm _),integral_zero]
    exact indicator_nonneg (fun _ _ => hL.le) _
  rw [integral_indicator_const _ hD.compl,smul_eq_mul,mul_comm]

private theorem density_high (hd : 4 ≤ (d:ℝ)) {t L : ℝ} (hL : 0 < L)
    (ht : t^2 ≤ (d:ℝ)/4) :
    (pairLaw d).real {p | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity t (shift t p)} ≤ 6/L := by
  let S := {p : ProbePair d | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity t (shift t p)}
  have hm : Measurable (fun p : ProbePair d => radiusSq p.1) := by unfold radiusSq;fun_prop
  have hs : MeasurableSet S := (measurableSet_le hm measurable_const).inter
    (measurableSet_le measurable_const ((shiftDensity_measurable t).comp
      (shift_continuous t).measurable))
  have hi : Integrable (S.indicator (1 : ProbePair d → ℝ)) (pairLaw d) :=
    (integrable_const (μ := pairLaw d) (1:ℝ)).indicator hs
  change (pairLaw d).real S ≤ _
  rw [← integral_indicator_one hs,integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (6/L)) ?_).trans_eq (by simp)
  intro g
  by_cases hg : radiusSq g ≤ 2*d
  · obtain ⟨hj,hb⟩ := shiftDensity_mean hd g hg ht
    let U := {x | L ≤ shiftDensity t (x - t • rowVector g)}
    have hu : MeasurableSet U := measurableSet_le measurable_const
      ((shiftDensity_measurable t).comp (by fun_prop : Measurable
        (fun x : MatE d => x - t • rowVector g)))
    have he : (fun x => S.indicator (1 : ProbePair d → ℝ) (g,x)) = U.indicator 1 := by
      ext x
      simp [S,U,shift,hg,indicator]
    dsimp only
    rw [he,integral_indicator_one hu,le_div_iff₀ hL,mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => shiftDensity_nonneg _ _) hj L).trans hb
  have hu (x : MatE d) : (g,x) ∉ S := fun h => hg h.1
  simp only [indicator_of_notMem (hu _),integral_zero]
  positivity

theorem shiftedException_le (hd : 4 ≤ d) {D : Set (MatE d)} (hD : MeasurableSet D)
    {t L : ℝ} (ht : t^2 ≤ (d:ℝ)/4) (hL : 0 < L) :
    shiftedException t D ≤ L*(stdGaussian (MatE d)).real Dᶜ + 6/L + Real.exp (-((d:ℝ)/16)) := by
  let S := {p : ProbePair d | shift t p ∉ D ∧ shiftDensity t (shift t p) < L}
  let U := {p : ProbePair d | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity t (shift t p)}
  let R := {g : Fin d → ℝ | (d:ℝ) ≤ ∑ i, (g i ^ 2 -1)}
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr : (pairLaw d).real (R ×ˢ univ) ≤ Real.exp (-((d:ℝ)/16)) := by
    rw [pairLaw,Measure.real,Measure.prod_prod,measure_univ,mul_one]
    have h := Roadmap.chi_sum_upper_tail d (by omega) d hd'.le (by linarith)
    rw [show (d:ℝ)^2/(16*d) = (d:ℝ)/16 by field_simp] at h
    exact h
  have hs : {p | shift t p ∉ D} ⊆ S ∪ U ∪ (R ×ˢ univ) := by
    intro p hp
    rcases lt_or_ge (shiftDensity t (shift t p)) L with hl|hl
    · exact Or.inl (Or.inl ⟨hp,hl⟩)
    by_cases h : radiusSq p.1 ≤ 2*d
    · exact Or.inl (Or.inr ⟨h,hl⟩)
    refine Or.inr ⟨?_,mem_univ _⟩
    change (d:ℝ) ≤ ∑ i, (p.1 i ^ 2 -1)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    unfold radiusSq at h
    linarith
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (density_low hD t hL)
      (density_high (by exact_mod_cast hd) hL ht))) hr))

/-! ## The Gaussian exception threshold for the pilot section -/

private theorem polynomial_exception {D a : ℝ} (hd : 100 ≤ D) (hp : 32000 ≤ log D)
    (hl : log D ^ 2 ≤ D) (ha : a ≤ 1/D^18) :
    D^9*a + 6/D^9 + Real.exp (-(D/16)) ≤ 1/(8*D^8) := by
  have hD : 0 < D := by linarith
  have h : Real.exp (-(D/16)) ≤ 1/D^9 := by
    rw [one_div,← Real.exp_log (show 0 < D^9 by positivity),← Real.exp_neg,
      Real.log_pow,Real.exp_le_exp]
    norm_num
    nlinarith
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ D^9 by positivity)) le_rfl) h).trans ?_
  field_simp
  linarith

/-- An ordinary Gaussian probe event of probability at least
1 − d⁻¹⁸ suffices simultaneously for all translations before cutoff. -/
def GaussianTraces (K : SectionCone (MatE d)) : Prop :=
  ∃ D : Set (MatE d), MeasurableSet D ∧
    (stdGaussian (MatE d)).real Dᶜ ≤ 1/(d:ℝ)^18 ∧
    ∀ x ∈ D, x ∈ lengthWindow K → ProbeTraces K x

open private PilotWidth.cutoff_size from roadmap.ellipsoid_clt_row_typical
open private PilotWidth.dim_bound from roadmap.ellipsoid_clt_row_tail

theorem GaussianTraces.shifted {K : SectionCone (MatE d)} (h : GaussianTraces K)
    (hd : 100 ≤ d) (hp : 32000 ≤ log d) (hl : (d:ℝ)*log d ^ 126 ≤ K.dimension) :
    ShiftedTraces K := by
  obtain ⟨D,hD,hb,he⟩ := h
  have hd' : 100 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD' : 0 < (d:ℝ) := by linarith
  obtain ⟨hdp,_,hu,_⟩ := PilotWidth.cutoff_size (by linarith : 1 ≤ (d:ℝ))
    (by linarith : 4 ≤ log d) hl (PilotWidth.dim_bound K)
  have hh (t : ℝ) (ht : |t| ≤ cutoffTime K) : shiftedException t D ≤ 1/(8*(d:ℝ)^8) := by
    have h1 : 2*|t| ≤ √d := (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hu
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hD'.le,mul_pow,sq_abs] at h2
    exact (shiftedException_le (by omega) hD (by linarith : t^2 ≤ (d:ℝ)/4)
      (show 0 < (d:ℝ)^9 by positivity)).trans (polynomial_exception hd' hp hdp hb)
  refine ⟨D,hD,fun t ht => ?_,he⟩
  exact (add_le_add (hh t (by rw [abs_of_nonneg ht.1];exact ht.2))
    (hh (-t) (by rw [abs_neg,abs_of_nonneg ht.1];exact ht.2))).trans_eq (by field_simp;ring)

open Filter

/-- The entire truncated row estimate reduces to trace tests for an
ordinary Gaussian probe. The exceptional set need not be stable under
translation by a rank-one matrix.
Paper: Successive sections, Section 4, equation (7). -/
theorem truncatedEstimate_of_gaussian {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (ht : ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d → GaussianTraces (prefixCone v l)) :
    TruncatedEstimate m := by
  apply truncatedEstimate_of_traces hm
  filter_upwards [ht,width_lower hm,eventually_ge_atTop 100,
    log_atTop.eventually_ge_atTop 32000] with d ht' hw hd hp
  intro l hl v hv
  exact (ht' l hl v hv).shifted hd hp (hw l hl v hv).2

end PilotWidth
end EllipsoidFitting.CriticalCLT
