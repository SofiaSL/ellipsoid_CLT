import Ellipsoid.CLT.loss_bracket
import Ellipsoid.CLT.loss_concentration
import Ellipsoid.CLT.loss_balance
import Ellipsoid.CLT.loss_frequency
import Ellipsoid.CLT.loss_moments_stopped

/-! # Transport of the predictable variance at two frequencies

The real parts of the two compensated transforms have asymptotically constant
expectations. Their imaginary parts are uniformly small. In the one-step
estimate the changes in the squared imaginary part and squared modulus pay
for the correlation between the fresh loss and the new conditional probe law.
These changes telescope before the small parameter is sent to zero.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open CenteredLoss
variable {d n : ℕ} {m : ℕ → ℕ} {x t δ s : ℝ}

def atStop (τ : Checkpoint d n) (l : ℕ) (v : Sample d n) := min l (τ.time v)

lemma stop_price (τ : Checkpoint d n) (l : ℕ) (v : Sample d n) : spent (atStop τ l v) v ≤ 1 ∧ bracket (atStop τ l v) v ≤ 4 :=
  ⟨(spent_mono v (min_le_right _ _)).trans (τ.bounds v).1,
   (bracket_mono v (min_le_right _ _)).trans (τ.bounds v).2⟩

lemma meas_atStop (τ : Checkpoint d n) {l : ℕ} {E : Type*} [MeasurableSpace E]
    {F : ℕ → Sample d n → E} (hF : ∀ i ≤ l, Measurable (F i)) :
    Measurable (fun v => F (atStop τ l v) v) := by
  classical
  induction l with
  | zero => simpa [atStop] using hF 0 le_rfl
  | succ l ih =>
    have he : (fun v => F (atStop τ (l+1) v) v) =
        {v | l < τ.time v}.piecewise (F (l+1)) (fun v => F (atStop τ l v) v) := by
      funext v
      by_cases h : l < τ.time v
      · simp [Set.piecewise, h, atStop]
      simp [Set.piecewise, h, atStop, min_eq_right (not_lt.mp h),
        min_eq_right (show τ.time v ≤ l+1 by omega)]
    rw [he]
    exact Measurable.piecewise (measurableSet_lt measurable_const τ.meas) (hF _ le_rfl)
      (ih fun i hi => hF i (by omega))

private def potential (s δ : ℝ) (z : ℂ) : ℝ := s * z.re - 1/δ * z.im^2 - 3*δ * ‖z‖^2

private def correction (t δ : ℝ) (i : ℕ) (v : Sample d n) :=
  100 / δ * (2 * spent i v + (i:ℝ) * mismatch t d) + 100 * δ * bracket i v

private def account (s δ t : ℝ) (i : ℕ) (v : Sample d n) :=
  potential s δ (testCF t i v) - correction t δ i v

private def moment (i : ℕ) (v : Sample d n) :=
  |stoppedX offset inBand i v|^3 + stoppedV offset inBand i v ^ 2

private lemma moment_nonneg (i : ℕ) (v : Sample d n) : 0 ≤ moment i v := by
  unfold moment
  positivity

private lemma int_moment (i : ℕ) :
    Integrable (moment i) (pilotLawMeasure d n) :=
  (adapted_band.third i).add (adapted_band.square i)

private lemma int_potential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℂ} (hm : Measurable Z) (hb : ∀ v, ‖Z v‖ ≤ 1) (s δ : ℝ) :
    Integrable (fun v => potential s δ (Z v)) μ ∧
      (∫ v, potential s δ (Z v) ∂μ) = s * (∫ v, (Z v).re ∂μ) -
        1/δ * (∫ v, (Z v).im^2 ∂μ) - 3*δ * (∫ v, ‖Z v‖^2 ∂μ) := by
  have hz : MemLp Z 2 μ := MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall hb)
  have hr : Integrable (fun v => s * (Z v).re) μ := (hz.integrable one_le_two).re.const_mul s
  have hi : Integrable (fun v => 1/δ * (Z v).im^2) μ :=
    ((MemLp.of_bound hm.im.aestronglyMeasurable 1 (.of_forall fun w =>
      (Real.norm_eq_abs _).le.trans ((Complex.abs_im_le_norm _).trans (hb w))) :
      MemLp (fun w => (Z w).im) 2 μ).integrable_sq).const_mul _
  have hn := hz.norm.integrable_sq.const_mul (3*δ)
  refine ⟨(hr.sub hi).sub hn, ?_⟩
  unfold potential
  rw [integral_sub (hr.sub' hi) hn, integral_sub hr hi, integral_const_mul,
    integral_const_mul, integral_const_mul]

private lemma int_spent (τ : Checkpoint d n) (hd : 0 < d) (j : ℕ) (hj : j ≤ n) :
    Integrable (fun v : Sample d n => spent (atStop τ j v) v) (pilotLawMeasure d n) := by
  have hm := meas_atStop τ (n := n) (l := j) (F := spent) (fun i hi => spent_meas hd (hi.trans hj))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact (stop_price τ j v).1
  exact sum_nonneg (s := range (atStop τ j v)) fun i _ => stepCost_nonneg i v

private lemma int_account (τ : Checkpoint d n) (hd : 0 < d) (j : ℕ) (hj : j ≤ n) (s δ t : ℝ) :
    Integrable (fun v : Sample d n => account s δ t (atStop τ j v) v) (pilotLawMeasure d n) := by
  have hc : Integrable (fun v => (atStop τ j v : ℝ)) (pilotLawMeasure d n) := by
    refine Integrable.of_bound (meas_atStop τ (l := j) (F := fun i _ => (i:ℝ))
      (fun _ _ => measurable_const)).aestronglyMeasurable j (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (min_le_left _ _)
  have hv : Integrable (fun v => bracket (atStop τ j v) v) (pilotLawMeasure d n) := by
    refine Integrable.of_bound (meas_atStop τ (l := j) (F := bracket)
      (fun i _ => bracket_meas i)).aestronglyMeasurable 4 (.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bracket_nonneg _ _)]
    exact (stop_price τ j v).2
  have hm := meas_atStop τ (n := n) (l := j) (F := testCF t) (fun i _ => testCF_meas t i)
  exact (int_potential hm (fun v => testCF_bound _ _ _) s δ).1.sub
    (((((int_spent τ hd j hj).const_mul 2).add (hc.mul_const (mismatch t d))).const_mul
      (100/δ)).add (hv.const_mul (100*δ)))

private lemma account_past (hd : 0 < d) (s δ t : ℝ) (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) :
    account s δ t i.val (Function.update v i g) = account s δ t i.val v := by
  rw [account, testCF_past, correction, spent_update hd v i (by omega),
    bracket_update v i (by omega)]
  rfl

private lemma correction_update (hd : 0 < d) (δ t : ℝ) (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) :
    correction t δ (i.val+1) (Function.update v i g) = correction t δ (i.val+1) v := by
  rw [correction, spent_update hd v i le_rfl, bracket_update v i le_rfl]
  rfl

private lemma account_step (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hs : |s| ≤ 1)
    (ht : t = 1 ∨ t = 2) (v : Sample d n) (i : Fin n)
    (him : |(testCF t i.val v).im| ≤ δ^2) (hi : v ∈ inBand i.val) :
    (∫ g, account s δ t (i.val+1) (Function.update v i g) ∂standardPointLaw d) -
      account s δ t i.val v ≤
    100/δ * ∫ g, moment i.val (Function.update v i g) ∂standardPointLaw d := by
  let X := fun g => stoppedX offset inBand i.val (Function.update v i g)
  let Z := fun g => testCF t (i.val+1) (Function.update v i g)
  have hx : MemLp X 3 (standardPointLaw d) := by
    have hm : Measurable X := (adapted_band.measX _).comp (by fun_prop)
    obtain ⟨L,hL⟩ := adapted_band.boundX (m := n) (d := d) i.val
    exact MemLp.of_bound hm.aestronglyMeasurable L
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hL _))
  have hz : Measurable Z := (testCF_meas _ _).comp (by fun_prop)
  have hb (g) : ‖Z g‖ ≤ 1 := testCF_bound _ _ _
  have hv : (∫ g, X g ^ 2 ∂standardPointLaw d) = stoppedV offset inBand i.val v := by
    rw [stoppedV, fresh, dite_eq_left i.isLt]
  have hu : |t| ≤ 2 := by rcases ht with rfl | rfl <;> norm_num
  have ha := balance hx hz hb (testCF_bound t i.val v) him hδ hδ' hu
    (adapted_band.meanX v i) hv (frequency_step hd ht v i hi)
  have hw := (le_abs_self _).trans ((abs_mul s _).le.trans
    ((mul_le_of_le_one_left (abs_nonneg _) hs).trans ha))
  have hp := int_potential (μ := standardPointLaw d) hz hb s δ
  have hx' : Integrable (fun g => |X g|^3) (standardPointLaw d) := by
    simpa [Real.norm_eq_abs] using (hx.integrable_norm_pow (p := 3) (by decide))
  simp only [account, correction_update hd δ t v i, moment, adapted_band.pastV _ v i le_rfl]
  rw [integral_sub hp.1 (integrable_const _), hp.2, integral_add hx' (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, correction, bracket_succ, spent, total,
    sum_range_succ, Nat.cast_add, Nat.cast_one, potential]
  linarith only [hw]

open private RowVariation.redraw from Ellipsoid.CLT.row_gaussian

private lemma update_ineq (i : Fin n) {F G H : Sample d n → ℝ}
    (hF : Integrable F (pilotLawMeasure d n)) (hG : Integrable G (pilotLawMeasure d n))
    (hH : Integrable H (pilotLawMeasure d n)) (a : ℝ)
    (hp : ∀ v, (∫ g, F (Function.update v i g) ∂standardPointLaw d) -
      (∫ g, G (Function.update v i g) ∂standardPointLaw d) ≤
      a * (∫ g, H (Function.update v i g) ∂standardPointLaw d)) :
    (∫ v, F v ∂pilotLawMeasure d n) - (∫ v, G v ∂pilotLawMeasure d n) ≤
      a * ∫ v, H v ∂pilotLawMeasure d n := by
  have hf := ((RowVariation.redraw d i).integrable_comp_of_integrable hF).integral_prod_left
  have hg := ((RowVariation.redraw d i).integrable_comp_of_integrable hG).integral_prod_left
  have hh := ((RowVariation.redraw d i).integrable_comp_of_integrable hH).integral_prod_left
  rw [← integral_update i hF, ← integral_update i hG, ← integral_update i hH, ← integral_const_mul]
  simp only [Function.comp_def] at hf hg hh
  rw [← integral_sub hf hg]
  exact integral_mono (hf.sub hg) (hh.const_mul _) hp

private lemma transport (τ : Checkpoint d n) (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hs : |s| ≤ 1)
    (ht : t = 1 ∨ t = 2) (him : ∀ (v : Sample d n) l, |(testCF t l v).im| ≤ δ^2) :
    (∫ v, account s δ t (τ.time v) v ∂pilotLawMeasure d n) -
      (∫ v, account s δ t 0 v ∂pilotLawMeasure d n) ≤
    100/δ * ∑ i ∈ range (pilotCount d n), ∫ v, moment i v ∂pilotLawMeasure d n := by
  let F := fun l (v : Sample d n) => account s δ t (atStop τ l v) v
  have he : (fun v : Sample d n => account s δ t (τ.time v) v) = F (pilotCount d n) :=
    funext fun v => by simp [F, atStop, min_eq_right (τ.le_count v)]
  rw [he]
  change (∫ v, F (pilotCount d n) v ∂pilotLawMeasure d n) - (∫ v, F 0 v ∂pilotLawMeasure d n) ≤ _
  rw [← sum_range_sub (fun l => ∫ v, F l v ∂pilotLawMeasure d n), Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hn : l < n := (mem_range.mp hl).trans_le (Nat.sub_le _ _)
  let i := (⟨l,hn⟩ : Fin n)
  apply update_ineq i (int_account τ hd _ hn _ _ _) (int_account τ hd _ hn.le _ _ _) (int_moment l) (100/δ)
  intro v
  by_cases hv : i.val < τ.time v
  · have hj (g) := (τ.past v i g).mpr hv
    have h1 (g) : atStop τ (l+1) (Function.update v i g) = l+1 := min_eq_left (hj g)
    have h0 (g) : atStop τ l (Function.update v i g) = l := min_eq_left (hj g).le
    simp only [h1, h0]
    have hp (g) : account s δ t l (Function.update v i g) = account s δ t l v := account_past hd s δ t v i g
    simp only [hp, integral_const, probReal_univ, one_smul]
    exact account_step hd hδ hδ' hs ht v i (him v i.val) ((active v _).mp (hv.trans_le (τ.le v))).1
  have h (g) : τ.time (Function.update v i g) ≤ l := not_lt.mp (mt (τ.past v i g).mp hv)
  have he' (g) : atStop τ (l+1) (Function.update v i g) = atStop τ l (Function.update v i g) := by
    rw [atStop, atStop, min_eq_right ((h g).trans (Nat.le_succ _)), min_eq_right (h g)]
  simp only [he', sub_self]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => moment_nonneg _ _)

private lemma spent_limit (τ : ∀ d, Checkpoint d (m d)) (hm : CriticalScale m x) :
    Tendsto (fun d => ∫ v, spent ((τ d).time v) v ∂pilotLawMeasure d (m d)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun d => hb.trans_le
    (integral_nonneg fun v => sum_nonneg (s := range ((τ d).time v)) fun i _ => stepCost_nonneg i v),
    fun b hb => ?_⟩
  have hp := half_pos hb
  filter_upwards [eventually_gt_atTop (0:ℕ), (spent_small hm _ hp).eventually_lt_const hp] with d hd h
  let A := {v : Sample d (m d) | b/2 < spent (pilotCount d (m d)) v}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (spent_meas hd (Nat.sub_le _ _))
  have hi := (integrable_const (μ := pilotLawMeasure d (m d)) (1:ℝ)).indicator ha
  have hu (v : Sample d (m d)) : spent ((τ d).time v) v ≤
      b/2 + A.indicator (fun _ => (1:ℝ)) v := by
    by_cases hv : v ∈ A
    · rw [indicator_of_mem hv]
      exact ((τ d).bounds v).1.trans (le_add_of_nonneg_left hp.le)
    rw [indicator_of_notMem hv, add_zero]
    exact (spent_mono v ((τ d).le_count v)).trans (le_of_not_gt hv)
  apply lt_of_le_of_lt (integral_mono_of_nonneg
    (.of_forall fun v => sum_nonneg (s := range ((τ d).time v)) fun l _ => stepCost_nonneg l v)
    ((integrable_const (b/2)).fun_add hi) (.of_forall hu))
  rw [integral_add (integrable_const _) hi, integral_indicator_const _ ha,
    integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one]
  exact (add_lt_add_right h _).trans_eq (add_halves b)

private lemma moment_limit (hm : CriticalScale m x) :
    Tendsto (fun d => ∑ l ∈ range (pilotCount d (m d)), ∫ v, moment l v
      ∂pilotLawMeasure d (m d)) atTop (𝓝 0) := by
  obtain ⟨hx,hv⟩ := stopped_errors hm (fun _ => inBand) (fun _ => adapted_band)
    (fun _ _ _ _ h => band_check h)
  have h := hx.add hv
  rw [add_zero] at h
  simpa only [moment, integral_add (adapted_band.third _) (adapted_band.square _),
    Finset.sum_add_distrib] using h

private lemma account_zero (hδ : 0 < δ) (s t : ℝ) (v : Sample d n) :
    account s δ t 0 v ≤ s * (testCF t 0 v).re := by
  simp only [account, potential, correction, spent, bracket, total, range_zero, sum_empty,
    Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

private lemma account_terminal (τ : Checkpoint d n) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (s t : ℝ) (v : Sample d n)
    (hi : |(testCF t (τ.time v) v).im| ≤ δ^2) :
    s * (testCF t (τ.time v) v).re ≤ account s δ t (τ.time v) v +
      100/δ * (2 * spent (τ.time v) v + (pilotCount d n : ℝ) * mismatch t d) + 404 * δ := by
  have hb : (testCF t (τ.time v) v).im ^ 2 ≤ δ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi.trans
      (by nlinarith only [hδ, hδ'] : δ^2 ≤ δ)) 2
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1 / δ by positivity)
  rw [show 1 / δ * δ^2 = δ by field_simp] at h1
  have h2 : ‖testCF t (τ.time v) v‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (testCF_bound t (τ.time v) v) 2
  have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (τ.le_count v))
    (show 0 ≤ mismatch t d from norm_nonneg _)
  unfold account potential correction
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hδ.le,
    mul_le_mul_of_nonneg_left (τ.bounds v).2 hδ.le,
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 100 / δ)]

private lemma mean_change (τ : Checkpoint d n) (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) (hs : |s| ≤ 1)
    (ht : t = 1 ∨ t = 2) (him : ∀ (v : Sample d n) l, |(testCF t l v).im| ≤ δ^2) :
    s * ((∫ v, (testCF t (τ.time v) v).re ∂pilotLawMeasure d n) -
      ∫ v, (testCF t 0 v).re ∂pilotLawMeasure d n) ≤
    100/δ * ((∑ i ∈ range (pilotCount d n), ∫ v, moment i v ∂pilotLawMeasure d n) +
      (2 * (∫ v, spent (τ.time v) v ∂pilotLawMeasure d n) +
        (pilotCount d n : ℝ) * mismatch t d)) + 404 * δ := by
  let μ := pilotLawMeasure d n
  let j := pilotCount d n
  have hj : j ≤ n := Nat.sub_le _ _
  have he (v : Sample d n) : atStop τ j v = τ.time v := min_eq_right (τ.le_count v)
  have ha := int_account τ hd j hj s δ t
  have hb := int_account τ hd (n := n) 0 (Nat.zero_le n) s δ t
  have hc := int_spent τ hd j hj
  have hm := meas_atStop τ (n := n) (l := j) (F := testCF t) (fun i _ => testCF_meas t i)
  simp only [he] at ha hc hm
  simp only [atStop, Nat.zero_min] at hb
  have h1 : Integrable (fun v => (testCF t (τ.time v) v).re) μ :=
    Integrable.of_bound hm.re.aestronglyMeasurable 1 (.of_forall fun v =>
      (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans (testCF_bound _ _ _)))
  have h0 : Integrable (fun v => (testCF t 0 v).re) μ :=
    Integrable.of_bound (testCF_meas t 0).re.aestronglyMeasurable 1 (.of_forall fun v =>
      (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans (testCF_bound _ _ _)))
  have hi := ((hc.const_mul 2).fun_add (integrable_const ((pilotCount d n : ℝ) * mismatch t d))).const_mul
    (100/δ)
  have lo := integral_mono hb (h0.const_mul s) (account_zero hδ s t)
  have up := integral_mono (h1.const_mul s) ((ha.fun_add hi).fun_add (integrable_const (404*δ)))
    (fun v => account_terminal τ hδ hδ' s t v (him v _))
  rw [integral_const_mul] at lo
  rw [integral_add (ha.fun_add hi) (integrable_const _), integral_add ha hi, integral_const_mul,
    integral_const_mul, integral_add (hc.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, integral_const, probReal_univ, one_smul, one_smul] at up
  linarith only [lo, up, transport τ hd hδ hδ' hs ht him]

/-- For each of the two frequencies, the expected test at any earlier stop tends
to the characteristic function of the initial centered projection energy.
Paper: Companion Proposition 8.3, diagonal case. -/
theorem testCF_transport (τ : ∀ d, Checkpoint d (m d))
    (hm : CriticalScale m x) (t : ℝ) (ht : t = 1 ∨ t = 2) :
    Tendsto (fun d => ∫ v, (testCF t ((τ d).time v) v).re ∂pilotLawMeasure d (m d)) atTop
      (𝓝 (Real.exp (-t^2 * ((sigmaSq + 1/2)/2)))) := by
  suffices h : Tendsto (fun d => (∫ v, (testCF t ((τ d).time v) v).re ∂pilotLawMeasure d (m d)) -
      ∫ v, (testCF t 0 v).re ∂pilotLawMeasure d (m d)) atTop (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using h.add (testCF_initial m t)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := min (ε/1000) (1/10)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ ≤ 1/10 := min_le_right _ _
  have hsmall : 404 * δ < ε/2 := by
    linarith only [show δ ≤ ε/1000 from min_le_left _ _, hε]
  have he := ((moment_limit hm).add (((spent_limit τ hm).const_mul 2).add
    (mismatch_small hm t))).const_mul (100/δ)
  simp only [mul_zero, add_zero] at he
  filter_upwards [he.eventually_lt_const (half_pos hε), eventually_gt_atTop (0:ℕ),
    testCF_im (δ^2) (by positivity)] with d hd hn hi
  have h := fun s (hs : |s| ≤ 1) => mean_change (τ d) hn hδ hδ' hs ht
    (fun (v : Sample d (m d)) i => hi v i t ht)
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith only [h (-1) (by norm_num),hd,hsmall]
  · linarith only [h 1 (by norm_num),hd,hsmall]

end EllipsoidFitting.CriticalCLT.PilotWidth
