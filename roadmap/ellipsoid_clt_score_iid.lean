import roadmap.ellipsoid_clt_score_tail

/-!
# Good independent weights and the length of the dependent weights
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix Finset
open scoped RealInnerProductSpace Topology
namespace EllipsoidFitting.CriticalCLT.Offset.Score
open TighterWindow Spectral
variable {d m : ℕ} {S : MatE d}

def slack (d : ℕ) := (d:ℝ)/log d^1000

theorem Large.slack_pos (h : Large d) : 0 < slack d := by
  have := h.hd
  have := h.pos
  unfold slack
  positivity

private theorem variance_cost (h : Large d) (hm : m = lastBlockSize d) :
    (m:ℝ)*15/(slack d)^2 ≤ 1/log d := by
  have hd := h.hd
  have hp := h.pos
  rw [hm]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.upper (by norm_num : (0:ℝ) ≤ 15))
    (by positivity)).trans ?_
  unfold slack
  field_simp
  have h1 : 15*log d^3001 ≤ log d^3002 := by
    rw [pow_succ _ 3001, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.big]) (by positivity)
  have h2 := h1.trans ((pow_le_pow_right₀ h.one (by decide : 3002 ≤ (10000:ℕ))).trans (h.gap.trans h.sd))
  linarith only [h2]

attribute [local irreducible] slack

theorem iid_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (h : Large d) (hm : m = lastBlockSize d)
    (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (h2 : (∫ x, f x^2 ∂μ) ≤ 15) {e : ℝ} (he : (∫ x, f x ∂μ) = e) :
    (Measure.pi fun _ : Fin m => μ).real
      {z | slack d < |(∑ i, f (z i))-m*e|} ≤ 1/log d := by
  let ν := Measure.pi fun _ : Fin m => μ
  let Z (i : Fin m) (z : Fin m → Ω) := f (z i)
  have hp (i : Fin m) := measurePreserving_eval (fun _ : Fin m => μ) i
  have hl := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hx (i) : MemLp (Z i) 2 ν := hl.comp_measurePreserving (hp i)
  have hind : iIndepFun Z ν :=
    iIndepFun_pi (μ:=fun _ : Fin m => μ) (X:=fun _ => f) (fun _ => hf.aemeasurable)
  have hs : MemLp (∑ i, Z i) 2 ν := memLp_finsetSum' _ fun i _ => hx i
  have h0 (i) : (∫ z, Z i z ∂ν) = e := (pull (hp i) (hl.integrable (by norm_num))).trans he
  have hmean : (∫ z, (∑ i, Z i) z ∂ν) = m*e := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hx i).integrable (by norm_num)]
    simp only [h0,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hv (i) : variance (Z i) ν ≤ 15 := by
    refine (variance_le_expectation_sq (hx i).aestronglyMeasurable).trans ?_
    exact (pull (hp i) hi).le.trans h2
  have hv' : variance (∑ i, Z i) ν ≤ m*15 := by
    rw [IndepFun.variance_sum (fun i _ => hx i) (fun _ _ _ _ hij => hind.indepFun hij)]
    exact (sum_le_sum fun i _ => hv i).trans_eq (by simp)
  have ha := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hs h.slack_pos)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),hmean] at ha
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (ha.trans ((div_le_div_of_nonneg_right hv' (sq_nonneg _)).trans (variance_cost h hm)))
  intro z hz
  simp only [Set.mem_ofPred_eq,Finset.sum_apply,Z] at *
  exact hz.le

def tested (S : MatE d) (v : Cloud d m) := ∑ i, test S (v i)^2

theorem tested_tail (h : Large d) (hm : m = lastBlockSize d) (hs : Reference S) :
    (pilotLawMeasure d m).real {v | slack d < |tested S v-m|} ≤ 1/log d := by
  have hi : Integrable (fun x => (test S x ^ 2)^2) (stdGaussianPi d) := by
    simp_rw [← pow_mul]
    exact test_int hs (by decide)
  have hf : Measurable (fun x => test S x ^ 2) := by
    unfold test testRow dotProduct mulVec; fun_prop
  simpa only [tested,mul_one] using! iid_error h hm hf hi
    (by simp_rw [← pow_mul]; exact test_fourth hs) (test_second hs)

private theorem scalar_tail (h : Large d) :
    (gaussianReal 0 1).real {x | log d < |x|} ≤ 2/(d:ℝ)^4 := by
  have hg : HasSubgaussianMGF id 1 (gaussianReal 0 1) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t,fun t => ?_⟩
    simp [mgf_id_gaussianReal]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hg.measure_ge_le h.pos.le) (hg.neg.measure_ge_le h.pos.le)).trans ?_))
  · intro x hx
    change log d < |x| at hx
    rcases lt_abs.mp hx with h'|h'
    · exact .inl h'.le
    · exact .inr (by change log d ≤ -x; linarith)
  · have hd := h.hd
    have he : exp (-log d ^2/(2*1)) ≤ 1/(d:ℝ)^4 := by
      rw [one_div,← exp_log (show 0 < (d:ℝ)^4 by positivity),← exp_neg,log_pow,exp_le_exp]
      norm_num
      nlinarith only [h.big]
    rw [NNReal.coe_one]
    exact (add_le_add he he).trans_eq (by ring)

def Good (d : ℕ) (u : Fin m → ℝ) :=
  |(∑ i, u i^2)-m| ≤ slack d ∧ |∑ i, u i^3| ≤ slack d ∧ ∀ i, |u i| ≤ log d

theorem good_tail (h : Large d) (hm : m = lastBlockSize d) :
    (stdGaussianPi m).real {u | ¬Good d u} ≤ 4/log d := by
  have h3 : Integrable (fun x : ℝ => (x^3)^2) (gaussianReal 0 1) := by
    simp_rw [← pow_mul]
    exact Graph.gaussian_pow_integrable _ _
  have hc : (∫ x : ℝ, x^3 ∂gaussianReal 0 1) = 0 := by
    have hp : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩
    have he := pull hp (Graph.gaussian_pow_integrable 1 3)
    simp only [show ∀ x : ℝ, (-x)^3 = -(x^3) by intro; ring,integral_neg] at he
    linarith
  have h6 : (∫ x : ℝ, (x^3)^2 ∂gaussianReal 0 1) ≤ 15 := by
    simp_rw [show ∀ x : ℝ, (x^3)^2 = (x^2)^3 by intro; ring]
    rw [integral_sq_pow_gaussian]
    norm_num [prod_range_succ]
  have ha := iid_error h hm (f:=fun x : ℝ => x^2) (by fun_prop)
    (integrable_sq_pow_gaussian 2)
    (by rw [integral_sq_pow_gaussian]; norm_num [prod_range_succ])
    (e:=1) (by simpa using integral_sq_pow_gaussian 1)
  have hb := iid_error h hm (f:=fun x : ℝ => x^3) (by fun_prop) h3 h6 hc
  simp only [mul_one,mul_zero,sub_zero] at ha hb
  have hu : (stdGaussianPi m).real (⋃ i, {u | log d < |u i|}) ≤ 2/log d := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hd := h.hd
    have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hp := h.pos
    have he (i : Fin m) : (stdGaussianPi m).real {u | log d < |u i|} ≤ 2/(d:ℝ)^4 :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        ((measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).measure_preimage_le
          {x | log d < |x|})).trans (scalar_tail h)
    refine (sum_le_sum fun i _ => he i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le.trans h.hm :
      (m:ℝ) ≤ (d:ℝ)^2) (by positivity : 0 ≤ 2/(d:ℝ)^4)).trans ?_
    field_simp
    exact (h.ld.trans h.sd).trans (le_self_pow₀ h1 (by decide))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add ha ((measureReal_union_le _ _).trans (add_le_add hb hu))).trans_eq (by ring)))
  intro x hx
  by_contra hn
  apply hx
  exact ⟨le_of_not_gt fun hh => hn (.inl hh),le_of_not_gt fun hh => hn (.inr (.inl hh)),
    fun i => le_of_not_gt fun hh => hn (.inr (.inr (Set.mem_iUnion.mpr ⟨i,hh⟩)))⟩
end EllipsoidFitting.CriticalCLT.Offset.Score
