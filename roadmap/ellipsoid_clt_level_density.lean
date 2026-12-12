import roadmap.ellipsoid_clt_level_average

/-!
# Probability of exceptional translated probes for fixed levels

The exponential moment of two incoming rows remains bounded when
the scalar centering coefficient is in the interval from zero to two.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Level
open TighterWindow
open PilotWidth (ProbePair pairLaw)

variable {d : ℕ} (θ : ℝ)

open private PilotWidth.outer_inner PilotWidth.dot_exp from roadmap.ellipsoid_clt_row_density

/-! ## Probability transfer -/

def shiftedPair (T : ℝ) (p : ProbePair d) := (p.1,shift θ T p)

theorem probability_translate (T : ℝ) (S : Set (ProbePair d)) (hs : MeasurableSet S) :
    (pairLaw d).real (shiftedPair θ T ⁻¹' S) =
      ∫ x, ∫ g, S.indicator (fun p => weight θ T p.1 p.2) (g,x) ∂standardPointLaw d
        ∂stdGaussian (MatE d) := by
  have hm : Measurable (shiftedPair (d := d) θ T) :=
    measurable_fst.prodMk (shift_continuous θ T).measurable
  have hi : Integrable ((shiftedPair θ T ⁻¹' S).indicator (1 : ProbePair d → ℝ)) (pairLaw d) :=
    (integrable_const (1:ℝ)).indicator (hm hs)
  have hj := (weight_integrable θ T).indicator hs
  rw [← integral_indicator_one (hm hs),integral_prod _ hi,← integral_prod_symm _ hj,
    integral_prod _ hj]
  refine integral_congr_ae (.of_forall fun g => ?_)
  let B := Prod.mk g ⁻¹' S
  have hb : MeasurableSet B := measurable_prodMk_left hs
  have hu : Measurable (B.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hb
  refine (probe_translate θ T g hu).trans ?_
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : (g,x) ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ B from hx),mul_one]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ B from hx),mul_zero]

def shiftedException (T : ℝ) (D : Set (MatE d)) :=
  (pairLaw d).real {p | shift θ T p ∉ D}

private theorem row_overlap (g h : Fin d → ℝ) :
    let c := 1-θ/(d:ℝ)
    ⟪rowVector θ g,rowVector θ h⟫ =
      ((g ⬝ᵥ h)^2-c*radiusSq g-c*radiusSq h+(d:ℝ)*c^2)/(2*d^2) := by
  intro c
  have he (v : Fin d → ℝ) : v ⬝ᵥ v = radiusSq v := by simp [radiusSq,dotProduct,sq]
  rw [rowVector,rowVector,inner_ofMat,toMat_ofMat,row,row,
    frobInner_smul_left,frobInner_comm,frobInner_smul_left,← mul_assoc,← sq,inv_pow,
    mul_pow,Real.sq_sqrt (by norm_num),← div_eq_inv_mul]
  congr 1
  rw [frobInner_sub_right,frobInner_comm _ (vecMulVec g g),frobInner_sub_right,
    PilotWidth.outer_inner,frobInner_comm _ ((1 - _) • _),frobInner_smul_left,frobInner_one_left,
    trace_vecMulVec,he,frobInner_comm _ ((1 - _) • _),frobInner_smul_left,frobInner_one_left,
    trace_sub,trace_vecMulVec,he,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
  unfold c
  ring

private theorem inner_upper (hd : 4 ≤ (d:ℝ)) (ha : |θ| ≤ d) (g h : Fin d → ℝ)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    t^2*⟪rowVector θ g,rowVector θ h⟫ ≤ 1 + (g ⬝ᵥ h)^2/(8*d) := by
  have hD : 0 < (d:ℝ) := by linarith
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  let c := 1-θ/(d:ℝ)
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith))
  have hc' : c ≤ 2 := by
    unfold c
    linarith only [(le_div_iff₀ hD).mpr (show (-1:ℝ)*d ≤ θ by linarith)]
  have hu : ⟪rowVector θ g,rowVector θ h⟫ ≤ ((g ⬝ᵥ h)^2 + 4*(d:ℝ))/(2*d^2) := by
    rw [row_overlap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr (v : Fin d → ℝ) : 0 ≤ c*radiusSq v := by unfold radiusSq; positivity
    change (g ⬝ᵥ h)^2-c*radiusSq g-c*radiusSq h+(d:ℝ)*c^2 ≤ _
    linarith only [hr g,hr h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' 2) hD.le]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg t)).trans
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
  field_simp
  linarith

theorem row_overlap_exp (hd : 4 ≤ (d:ℝ)) (ha : |θ| ≤ d) (g : Fin d → ℝ) (hg : radiusSq g ≤ 2*d)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    Integrable (fun h => Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫)) (standardPointLaw d) ∧
      (∫ h, Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫) ∂standardPointLaw d) ≤ 6 := by
  obtain ⟨hi,hb⟩ := PilotWidth.dot_exp (by linarith : 0 < (d:ℝ)) g hg
  have hm (h) : Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫) ≤
      Real.exp 1 * Real.exp ((g ⬝ᵥ h)^2/(8*d)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    exact inner_upper θ hd ha g h ht
  have hc := continuous_rowVector (d := d) θ
  have hj := hi.const_mul (Real.exp 1)
  have hu : Integrable (fun h => Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫)) (standardPointLaw d) :=
    hj.mono_nonneg (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall hm)
  refine ⟨hu,(integral_mono hu hj hm).trans ?_⟩
  rw [integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le, Real.exp_one_lt_d9]

/-! ## Density measured at a translated probe -/

def shiftDensity (t : ℝ) (x : MatE d) := ∫ g, weight θ t g x ∂standardPointLaw d

theorem shiftDensity_measurable (t : ℝ) : Measurable (shiftDensity (d := d) θ t) :=
  ((weight_continuous θ t).stronglyMeasurable.integral_prod_left' (μ := standardPointLaw d)).measurable

theorem shiftDensity_nonneg (t : ℝ) (x : MatE d) : 0 ≤ shiftDensity θ t x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private theorem weight_shift (g h : Fin d → ℝ) (t : ℝ) (x : MatE d) :
    weight θ t h (x - t • rowVector θ g) =
      Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫) * weight θ t h x := by
  rw [weight,weight,inner_sub_right,real_inner_smul_right,real_inner_comm (rowVector θ g),
    ← Real.exp_add]
  congr 1
  ring

private theorem weight_shift_mean (g h : Fin d → ℝ) (t : ℝ) :
    (∫ x, weight θ t h (x - t • rowVector θ g) ∂stdGaussian (MatE d)) =
      Real.exp (t^2*⟪rowVector θ g,rowVector θ h⟫) := by
  simp_rw [weight_shift]
  rw [integral_const_mul,weight_normalized,mul_one]

theorem shiftDensity_mean (hd : 4 ≤ (d:ℝ)) (ha : |θ| ≤ d) (g : Fin d → ℝ) (hg : radiusSq g ≤ 2*d)
    {t : ℝ} (ht : t^2 ≤ (d:ℝ)/4) :
    Integrable (fun x => shiftDensity θ t (x - t • rowVector θ g)) (stdGaussian (MatE d)) ∧
      (∫ x, shiftDensity θ t (x - t • rowVector θ g) ∂stdGaussian (MatE d)) ≤ 6 := by
  obtain ⟨hi,hb⟩ := row_overlap_exp θ hd ha g hg ht
  let F := fun p : ProbePair d => weight θ t p.1 (p.2 - t • rowVector θ g)
  have hm : Continuous F := by
    have hc := continuous_rowVector (d := d) θ
    unfold F weight
    fun_prop
  have hn (p) : 0 ≤ F p := (Real.exp_pos _).le
  have hu : Integrable F (pairLaw d) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall fun h =>
      Integrable.of_integral_ne_zero (show (∫ x, F (h,x) ∂stdGaussian (MatE d)) ≠ 0 from
        (weight_shift_mean θ g h t).trans_ne (Real.exp_pos _).ne'),?_⟩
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
    (pairLaw d).real {p | shift θ t p ∉ D ∧ shiftDensity θ t (shift θ t p) < L} ≤
      L*(stdGaussian (MatE d)).real Dᶜ := by
  let S := {p : ProbePair d | p.2 ∉ D ∧ shiftDensity θ t p.2 < L}
  have hs : MeasurableSet S := measurable_snd
    (hD.compl.inter (measurableSet_lt (shiftDensity_measurable θ t) measurable_const))
  have h := (weight_integrable θ t (d := d)).indicator hs
  have hi := (integrable_const (μ := stdGaussian (MatE d)) L).indicator hD.compl
  change (pairLaw d).real (shiftedPair θ t ⁻¹' S) ≤ _
  rw [probability_translate θ t _ hs]
  refine (integral_mono h.integral_prod_right hi ?_).trans_eq ?_
  · intro x
    by_cases hx : x ∉ D ∧ shiftDensity θ t x < L
    · have hm (g : Fin d → ℝ) : (g,x) ∈ S := hx
      simp only [indicator_of_mem (hm _),indicator_of_mem (show x ∈ Dᶜ from hx.1)]
      exact hx.2.le
    have hm (g : Fin d → ℝ) : (g,x) ∉ S := hx
    simp only [indicator_of_notMem (hm _),integral_zero]
    exact indicator_nonneg (fun _ _ => hL.le) _
  rw [integral_indicator_const _ hD.compl,smul_eq_mul,mul_comm]

private theorem density_high (hd : 4 ≤ (d:ℝ)) (ha : |θ| ≤ d) {t L : ℝ} (hL : 0 < L)
    (ht : t^2 ≤ (d:ℝ)/4) :
    (pairLaw d).real {p | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity θ t (shift θ t p)} ≤ 6/L := by
  let S := {p : ProbePair d | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity θ t (shift θ t p)}
  have hm : Measurable (fun p : ProbePair d => radiusSq p.1) := by unfold radiusSq;fun_prop
  have hs : MeasurableSet S := (measurableSet_le hm measurable_const).inter
    (measurableSet_le measurable_const ((shiftDensity_measurable θ t).comp
      (shift_continuous θ t).measurable))
  have hi : Integrable (S.indicator (1 : ProbePair d → ℝ)) (pairLaw d) :=
    (integrable_const (μ := pairLaw d) (1:ℝ)).indicator hs
  change (pairLaw d).real S ≤ _
  rw [← integral_indicator_one hs,integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const (6/L)) ?_).trans_eq (by simp)
  intro g
  by_cases hg : radiusSq g ≤ 2*d
  · obtain ⟨hj,hb⟩ := shiftDensity_mean θ hd ha g hg ht
    let U := {x | L ≤ shiftDensity θ t (x - t • rowVector θ g)}
    have hu : MeasurableSet U := measurableSet_le measurable_const
      ((shiftDensity_measurable θ t).comp (by fun_prop : Measurable
        (fun x : MatE d => x - t • rowVector θ g)))
    have he : (fun x => S.indicator (1 : ProbePair d → ℝ) (g,x)) = U.indicator 1 := by
      ext x
      simp [S,U,shift,hg,indicator]
    dsimp only
    rw [he,integral_indicator_one hu,le_div_iff₀ hL,mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => shiftDensity_nonneg θ _ _) hj L).trans hb
  have hu (x : MatE d) : (g,x) ∉ S := fun h => hg h.1
  simp only [indicator_of_notMem (hu _),integral_zero]
  positivity

theorem shiftedException_le (hd : 4 ≤ d) (ha : |θ| ≤ d) {D : Set (MatE d)} (hD : MeasurableSet D)
    {t L : ℝ} (ht : t^2 ≤ (d:ℝ)/4) (hL : 0 < L) :
    shiftedException θ t D ≤ L*(stdGaussian (MatE d)).real Dᶜ + 6/L + Real.exp (-((d:ℝ)/16)) := by
  let S := {p : ProbePair d | shift θ t p ∉ D ∧ shiftDensity θ t (shift θ t p) < L}
  let U := {p : ProbePair d | radiusSq p.1 ≤ 2*d ∧ L ≤ shiftDensity θ t (shift θ t p)}
  let R := {g : Fin d → ℝ | (d:ℝ) ≤ ∑ i, (g i ^ 2 -1)}
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr : (pairLaw d).real (R ×ˢ univ) ≤ Real.exp (-((d:ℝ)/16)) := by
    rw [pairLaw,Measure.real,Measure.prod_prod,measure_univ,mul_one]
    have h := Roadmap.chi_sum_upper_tail d (by omega) d hd'.le (by linarith)
    rw [show (d:ℝ)^2/(16*d) = (d:ℝ)/16 by field_simp] at h
    exact h
  have hs : {p | shift θ t p ∉ D} ⊆ S ∪ U ∪ (R ×ˢ univ) := by
    intro p hp
    rcases lt_or_ge (shiftDensity θ t (shift θ t p)) L with hl|hl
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
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (density_low θ hD t hL)
      (density_high θ (by exact_mod_cast hd) ha hL ht))) hr))


end EllipsoidFitting.CriticalCLT.Level
