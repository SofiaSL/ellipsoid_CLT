import roadmap.ellipsoid_clt_late_lipschitz

/-!
# Concentration of the two late mixed statistics

Extend from the bounded spectral region with a lower bound on the length
of the projection. Truncating the extension gives uniform control of
the error in its mean.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Matrix
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth.Late
open TighterWindow Spectral RowVariation GOE GOE.Mixed
variable {d j m : ℕ} {K : SectionCone (MatE d)} {g y x : MatE d}

open scoped NNReal
open private Offset.large_log Offset.log_eventually from roadmap.ellipsoid_clt_offset_pilot

theorem log_tail {D : ℝ} (hd : 0 < D) (hl : 1000000 ≤ log D) :
    exp (-(log D ^ 2/8)) ≤ 1/D^40 := by
  rw [one_div,← Real.exp_log (by positivity : 0 < D^40),← Real.exp_neg,Real.log_pow,
    Real.exp_le_exp]
  norm_num
  nlinarith

lemma reg_prob :
    ∀ᶠ d : ℕ in atTop, ∀ K : SectionCone (MatE d), (d:ℝ) ≤ K.dimension →
      (stdGaussian (MatE d)).real (regular K)ᶜ ≤ 8/(d:ℝ)^40 := by
  filter_upwards [Offset.large_log 1000000,Offset.log_eventually 3,eventually_gt_atTop (0:ℕ)]
    with d hl hp hd
  intro K hδ
  have hx : log d+10 ≤ √K.dimension/2 := by
    have h : 2*(log d+10) ≤ √K.dimension := Real.le_sqrt_of_sq_le
      (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log d))])
    linarith
  have he := log_tail (by positivity) hl
  have hy : exp (-((d:ℝ)/12500)) ≤ exp (-(log d ^ 2/8)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log d))])
  have ht := K.projection_length_tail (by linarith : 0 ≤ log d)
  have hu := good_tail hd
  have hz := measureReal_union_le (μ:=stdGaussian (MatE d)) (Good d)ᶜ
    {x | log d + 10 ≤ |‖K.proj x‖-√K.dimension|}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hz.trans ?_)
  · intro g hg
    by_cases h : g ∈ Good d
    · right
      have hn : ‖K.proj g‖ < √K.dimension/2 := lt_of_not_ge fun hh => hg ⟨h,hh⟩
      change log d + 10 ≤ |‖K.proj g‖-√K.dimension|
      linarith [neg_le_abs (‖K.proj g‖-√K.dimension)]
    · exact Or.inl h
  · apply (add_le_add hu ht).trans
    rw [show 8/(d:ℝ)^40 = 8*(1/(d:ℝ)^40) by ring]
    linarith only [he,hy]

def scale (K : SectionCone (MatE d)) := 20000*d/√K.dimension

theorem extension (hd : 2 ≤ d) (hδ : 0 < K.dimension) (hu : K.dimension ≤ (d:ℝ)^2)
    (b : Bool) :
    ∃ F : MatE d → ℝ, EqOn (score K b) F (regular K) ∧
      LipschitzWith (scale K).toNNReal F ∧ ∀ g, |F g| ≤ 72*d := by
  have hs : 0 ≤ scale K := by unfold scale;positivity
  have hL : LipschitzOnWith (scale K).toNNReal (score K b) (regular K) := by
    refine LipschitzOnWith.of_dist_le_mul fun g hg y hy => ?_
    rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ hs]
    exact score_lip hd hδ hu b hg hy
  obtain ⟨F,hF,hq⟩ := hL.extend_real
  refine ⟨_,?_,(hF.max_const (-(72*(d:ℝ)))).min_const (72*d),?_⟩
  · intro g hg
    have hh := abs_le.mp ((score_norm K b g).trans (score_good (by omega) b hg.1))
    dsimp only
    rw [← hq hg,max_eq_left hh.1,min_eq_left hh.2]
  · exact fun g => abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α:=ℝ) d]),
      min_le_right _ _⟩

lemma score_integrable (hd : 2 ≤ d) (K : SectionCone (MatE d)) (b : Bool) :
    Integrable (score K b) (stdGaussian (MatE d)) := by
  have h := (IsGaussian.memLp_id (stdGaussian (MatE d)) 4 (by norm_num)).integrable_norm_pow
    (p := 4) (by norm_num)
  exact (((integrable_const (1:ℝ)).fun_add h).const_mul (3*(d:ℝ))).mono'
    (score_meas _ _).aestronglyMeasurable (.of_forall fun g => by
      rw [Real.norm_eq_abs];exact (score_norm _ _ _).trans (test_growth hd b g))

lemma close_mean (hd : 2 ≤ d) (hhi : 1000000 ≤ (d:ℝ)) (b : Bool)
    (hp : (stdGaussian (MatE d)).real (regular K)ᶜ ≤ 8/(d:ℝ)^40)
    {F : MatE d → ℝ} (he : EqOn (score K b) F (regular K)) (hc : Continuous F)
    (hb : ∀ g, |F g| ≤ 72*d) :
    |mixed K (test b) - ∫ g, F g ∂stdGaussian (MatE d)| ≤ 1 := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hm : MeasurableSet (regular K) :=
    (good_meas d).inter (measurableSet_le measurable_const K.continuous_proj.norm.measurable)
  have hi := (IsGaussian.memLp_id (stdGaussian (MatE d)) 8 (by norm_num)).integrable_norm_pow
    (p := 8) (by norm_num)
  have hj := ((integrable_const (1:ℝ)).fun_add hi).const_mul ((80*(d:ℝ))^2/(d:ℝ)^20)
  have hk := (integrable_const (μ:=stdGaussian (MatE d)) ((d:ℝ)^20)).indicator hm.compl
  have hf : Integrable F (stdGaussian (MatE d)) :=
    Integrable.of_bound hc.aestronglyMeasurable (72*d)
      (.of_forall fun g => by rw [Real.norm_eq_abs];exact hb g)
  change |(∫ g, score K b g ∂stdGaussian (MatE d)) - _| ≤ _
  rw [← integral_sub (score_integrable hd _ _) hf,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hk.fun_add hj) (.of_forall fun g => ?_)).trans ?_
  · by_cases hg : g ∈ regular K
    · rw [he hg,sub_self,norm_zero,Set.indicator_of_notMem (notMem_compl_iff.mpr hg)]
      positivity
    rw [Set.indicator_of_mem (mem_compl hg),Real.norm_eq_abs]
    have h : |score K b g - F g| ≤ 80*d*(1+‖g‖^4) :=
      (abs_sub _ _).trans (by linarith [(score_norm K b g).trans (test_growth hd b g),hb g,
        show 0 ≤ (d:ℝ)*‖g‖^4 by positivity])
    apply h.trans
    generalize 80*(d:ℝ) = c
    have hD : 0 < (d:ℝ)^20 := by positivity
    generalize (d:ℝ)^20 = D at *
    field_simp
    rw [id_eq]
    nlinarith [sq_nonneg (D-c),sq_nonneg (D-c*‖g‖^4),sq_nonneg c,sq_nonneg (c*‖g‖^4)]
  · rw [integral_add hk hj,integral_indicator hm.compl,setIntegral_const,smul_eq_mul,
      integral_const_mul,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_right hp (by positivity)) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (eighth_moment d)) (by positivity))).trans ?_
    field_simp
    have h : 1 ≤ (d:ℝ) := by linarith
    linarith only [pow_le_pow_right₀ h (by decide : 2 ≤ 10),
      one_le_pow₀ h (n:=10),mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ (d:ℝ)^10),
      pow_le_pow_right₀ h (by decide : 11 ≤ 20)]

lemma tail (hd : 0 < d) (hl : 1000000 ≤ log d) (hδ : 0 < K.dimension)
    {F : MatE d → ℝ} (hF : LipschitzWith (scale K).toNNReal F) :
    (stdGaussian (MatE d)).real {g | scale K*log d ≤ |F g-∫ y, F y ∂stdGaussian (MatE d)|} ≤
      2/(d:ℝ)^40 := by
  have hp : 0 < scale K := by unfold scale; positivity
  have hf : LipschitzWith 1 (fun g => F g / scale K) := by
    refine LipschitzWith.of_dist_le_mul fun g h => ?_
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,
      NNReal.coe_one,one_mul,mul_comm,← Real.dist_eq,← Real.coe_toNNReal _ hp.le]
    exact hF.dist_le_mul _ _
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine (measure_mono ?_).trans ((concentration_matE hf (by linarith : 0 ≤ log d)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro g hg
    simp only [mem_ofPred_eq,integral_div,← sub_div,abs_div,abs_of_pos hp,le_div_iff₀ hp]
    rw [mul_comm]
    exact hg
  · rw [show 2/(d:ℝ)^40 = 2*(1/(d:ℝ)^40) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (log_tail (by positivity) hl)
    rw [exp_le_exp,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left pi_sq_lt_ten.le (sq_nonneg (log d))]

lemma cost {L D W : ℝ} (hd : 1 ≤ D) (hl : 1000000 ≤ L) (hw : D*L^126 ≤ W) :
    1+20000*D/√W*L ≤ (L^23)⁻¹*√W := by
  have hL : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hW : L^126 ≤ W := (le_mul_of_one_le_left (by positivity) hd).trans hw
  have hu : 2*L^23 ≤ √W := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ hW
    rw [mul_pow,← pow_mul,show (126:ℕ) = 23*2+80 by decide,pow_add]
    rw [mul_comm]
    gcongr
    linarith [le_self_pow₀ hL (by decide : (80:ℕ) ≠ 0)]
  have he : 40000*D*L^24 ≤ W := by
    apply le_trans _ hw
    rw [show (126:ℕ)=102+24 by decide,pow_add,← mul_assoc D,mul_comm (40000:ℝ)]
    gcongr
    linarith [le_self_pow₀ hL (by decide : (102:ℕ) ≠ 0)]
  have hW' : 0 < W := lt_of_lt_of_le (by positivity) hW
  field_simp
  nlinarith only [he,sq_sqrt hW'.le,mul_le_mul_of_nonneg_right hu (sqrt_nonneg W)]

def miss (K : SectionCone (MatE d)) (b : Bool) :=
  {g | 2*(log (d:ℝ)^23)⁻¹*√K.dimension < |score K b g|}

lemma miss_meas (K : SectionCone (MatE d)) (b : Bool) : MeasurableSet (miss K b) :=
  measurableSet_lt measurable_const (score_meas K b).abs

theorem miss_prob :
    ∀ᶠ d : ℕ in atTop, ∀ K : SectionCone (MatE d), K.dimension ≤ (d:ℝ)^2 →
      (d:ℝ)*log d^126 ≤ K.dimension → MixedBound K (log d ^ 23)⁻¹ →
      ∀ b : Bool, (stdGaussian (MatE d)).real (miss K b) ≤ 10/(d:ℝ)^40 := by
  filter_upwards [Offset.large_log 1000000,eventually_ge_atTop 1000000,reg_prob] with d hl hd hr
  intro K hu hδ hm b
  have hd' : 2 ≤ d := by omega
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hl' : 1 ≤ log d := by linarith
  have hδ' : (d:ℝ) ≤ K.dimension := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')).trans hδ
  have hp : 0 < K.dimension := by linarith
  have hreg := hr K hδ'
  obtain ⟨F,hF,hL,hB⟩ := extension hd' hp hu b
  have ht := tail (by omega) hl hp hL
  have he := close_mean hd' (by exact_mod_cast hd) b hreg hF hL.continuous hB
  have h0 : |mixed K (test b)| ≤ (log d ^ 23)⁻¹*√K.dimension := by
    cases b
    · exact hm.1
    · exact hm.2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hreg ht).trans_eq (by ring)))
  intro g hg
  by_cases hs : g ∈ regular K
  · right
    change 2*(log (d:ℝ)^23)⁻¹*√K.dimension < |score K b g| at hg
    rw [hF hs] at hg
    have h₁ := (abs_sub_le (F g) (∫ y, F y ∂stdGaussian (MatE d)) (mixed K (test b)))
    rw [abs_sub_comm] at he
    have h₂ := abs_sub_abs_le_abs_sub (F g) (mixed K (test b))
    rw [mem_ofPred]
    unfold scale
    linarith only [h₁,h₂,hg,he,h0,cost hh hl hδ]
  · exact Or.inl hs

end EllipsoidFitting.CriticalCLT.PilotWidth.Late
