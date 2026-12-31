import Ellipsoid.CLT.loss_stop

/-! # The martingale part of covariance transport

Reveal one row at a time and stop immediately before any row excluded by
the predictable sets. Orthogonality identifies the terminal second moment
with the sum of the conditional variances. Applying the identity again up
to the first crossing bounds the largest fluctuation on the whole interval.
-/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Covariance
open CenteredLoss PilotWidth

variable {d n j : ℕ} {ε : ℝ}
  {U : ℕ → Sample d n → ℝ} {A : ℕ → Set (Sample d n)}

/-- Unscaled change after subtracting its conditional mean, zero on excluded rows. -/
def innovation (U : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n)) (i : ℕ) :=
  (A i).indicator (fun v => U (i+1) v - U i v - drift U i v)

/-- The martingale part through the first k cuts.
Paper: Companion Proposition 8.3. -/
def martingale (U : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n)) (k : ℕ) (v : Sample d n) :=
  ∑ i ∈ range k, innovation U A i v

private def predictable (U : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n)) (i : ℕ) :=
  (A i).indicator (drift U i)

section Finite

variable (h : Adapted U A)
include h

private lemma delta_bound (i : ℕ) : ∃ L, ∀ v, |U (i+1) v - U i v| ≤ L := by
  obtain ⟨K, hK⟩ := h.bound (i+1)
  obtain ⟨L, hL⟩ := h.bound i
  exact ⟨K+L, fun v => (abs_sub _ _).trans (add_le_add (hK v) (hL v))⟩

private lemma innovation_meas (i : ℕ) : Measurable (innovation U A i) :=
  (((h.meas _).sub (h.meas _)).sub (h.meas_drift _)).indicator (h.measA i)

lemma innovation_lp (i : ℕ) : MemLp (innovation U A i) 2 (pilotLawMeasure d n) := by
  obtain ⟨K,hK⟩ := delta_bound h i
  refine MemLp.indicator (h.measA i).nullMeasurableSet
    (MemLp.of_bound (((h.meas _).sub (h.meas _)).sub (h.meas_drift _)).aestronglyMeasurable
      (K+K) (.of_forall fun v => ?_))
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (hK v) (abs_fresh_le hK i v))

private lemma predictable_lp (i : ℕ) : MemLp (predictable U A i) 2 (pilotLawMeasure d n) := by
  obtain ⟨K,hK⟩ := delta_bound h i
  refine MemLp.indicator (h.measA i).nullMeasurableSet
    (MemLp.of_bound (h.meas_drift i).aestronglyMeasurable K (.of_forall fun v => ?_))
  exact (Real.norm_eq_abs _).le.trans (abs_fresh_le hK i v)

lemma martingale_meas (k : ℕ) : Measurable (martingale U A k) :=
  Finset.measurable_sum (range k) fun i _ => innovation_meas h i

lemma martingale_lp (k : ℕ) : MemLp (martingale U A k) 2 (pilotLawMeasure d n) :=
  memLp_finsetSum (range k) fun i _ => innovation_lp h i

lemma martingale_past (v : Sample d n) (i : Fin n) (g : Fin d → ℝ) {k : ℕ} (hk : k ≤ i.val) :
    martingale U A k (Function.update v i g) = martingale U A k v := by
  unfold martingale
  refine sum_congr rfl fun l hl => ?_
  have hl' := (mem_range.mp hl).trans_le hk
  unfold innovation
  by_cases hv : v ∈ A l
  · rw [indicator_of_mem ((h.pastA _ v i hl'.le g).mpr hv), indicator_of_mem hv,
      h.past _ v i hl', h.past _ v i hl'.le, h.past_drift _ v i hl'.le]
  rw [indicator_of_notMem (mt (h.pastA _ v i hl'.le g).mp hv), indicator_of_notMem hv]

lemma innovation_mean (v : Sample d n) (i : Fin n) :
    (∫ g, innovation U A i.val (Function.update v i g) ∂standardPointLaw d) = 0 := by
  by_cases hv : v ∈ A i.val
  · let Y := fun g => U (i.val+1) (Function.update v i g) - U i.val v
    have hm : Measurable Y := ((h.meas _).comp (by fun_prop :
      Measurable (fun g => Function.update v i g))).sub_const _
    have hi : Integrable Y (standardPointLaw d) := by
      obtain ⟨K,hK⟩ := delta_bound h i.val
      refine Integrable.of_bound hm.aestronglyMeasurable K (.of_forall fun g => ?_)
      simpa only [Real.norm_eq_abs, Y, h.past i.val v i le_rfl] using hK (Function.update v i g)
    have he (g) : innovation U A i.val (Function.update v i g) = Y g - drift U i.val v := by
      rw [innovation, indicator_of_mem ((h.pastA _ v i le_rfl g).mpr hv), h.past i.val v i le_rfl,
        h.past_drift _ v i le_rfl]
    simp_rw [he]
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, drift,
      fresh, dite_eq_left i.isLt]
    simp only [h.past i.val v i le_rfl, Y, sub_self]
  have he (g) : innovation U A i.val (Function.update v i g) = 0 :=
    indicator_of_notMem (mt (h.pastA _ v i le_rfl g).mp hv) _
  simp only [he, integral_zero]

/-- Orthogonality to any square-integrable function of the old rows. -/
private lemma sq_step {F : Sample d n → ℝ} (i : Fin n) (hf : MemLp F 2 (pilotLawMeasure d n))
    (hp : ∀ v g, F (Function.update v i g) = F v) :
    (∫ v, (F v + innovation U A i.val v)^2 ∂pilotLawMeasure d n) =
      (∫ v, F v^2 ∂pilotLawMeasure d n) + ∫ v, innovation U A i.val v ^ 2 ∂pilotLawMeasure d n := by
  have hx := innovation_lp h i.val
  have hi : Integrable (fun v => F v * innovation U A i.val v) (pilotLawMeasure d n) :=
    hf.integrable_mul hx
  have ho : (∫ v, F v * innovation U A i.val v ∂pilotLawMeasure d n) = 0 := by
    rw [← integral_update i hi]
    simp only [hp, integral_const_mul, innovation_mean h, mul_zero, integral_zero]
  simp_rw [show ∀ a b : ℝ, (a+b)^2 = (a^2 + b^2) + 2 * (a*b) by intros; ring]
  rw [integral_add (hf.integrable_sq.fun_add hx.integrable_sq) (hi.const_mul _),
    integral_add hf.integrable_sq hx.integrable_sq, integral_const_mul, ho, mul_zero, add_zero]

omit h in
private lemma increment_eq (U : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n)) (i : ℕ)
    (v : Sample d n) :
    (A i).indicator (fun w => U (i+1) w - U i w) v =
      predictable U A i v + innovation U A i v := by
  by_cases hv : v ∈ A i <;> simp [predictable, innovation, hv]

lemma increment_lp (i : ℕ) :
    MemLp ((A i).indicator (fun w => U (i+1) w - U i w)) 2 (pilotLawMeasure d n) := by
  rw [funext (increment_eq U A i)]
  exact (predictable_lp h i).add (innovation_lp h i)

private lemma innovation_le (i : Fin n) :
    (∫ v, innovation U A i.val v ^ 2 ∂pilotLawMeasure d n) ≤
      ∫ v, ((A i.val).indicator (fun w => U (i.val+1) w - U i.val w) v)^2 ∂pilotLawMeasure d n := by
  have hp (v : Sample d n) (g : Fin d → ℝ) :
      predictable U A i.val (Function.update v i g) = predictable U A i.val v := by
    unfold predictable
    by_cases hv : v ∈ A i.val
    · rw [indicator_of_mem ((h.pastA _ v i le_rfl g).mpr hv), indicator_of_mem hv,
        h.past_drift _ v i le_rfl]
    rw [indicator_of_notMem (mt (h.pastA _ v i le_rfl g).mp hv), indicator_of_notMem hv]
  simp_rw [increment_eq]
  rw [sq_step h i (predictable_lp h _) hp]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

private lemma martingale_square (hj : j ≤ n) :
    (∫ v, martingale U A j v ^ 2 ∂pilotLawMeasure d n) =
      ∑ i ∈ range j, ∫ v, innovation U A i v ^ 2 ∂pilotLawMeasure d n := by
  induction j with
  | zero => simp [martingale]
  | succ k ih =>
    have he (v) : martingale U A (k+1) v = martingale U A k v + innovation U A k v :=
      sum_range_succ _ _
    let i : Fin n := ⟨k,hj⟩
    simp_rw [he]
    rw [sq_step h i (martingale_lp h k) (fun v g => martingale_past h v i g le_rfl),
      ih (Nat.le_of_succ_le hj), sum_range_succ]

/-- The second moment of the martingale equals the expected accumulated
conditional variance, even when the processes have different stopping times.
Paper: Companion Proposition 8.3. -/
theorem martingale_second (hj : j ≤ n) :
    (∫ v, martingale U A j v ^ 2 ∂pilotLawMeasure d n) =
      ∑ i ∈ range j, ∫ v, fresh (fun w => innovation U A i w ^ 2) i v ∂pilotLawMeasure d n := by
  rw [martingale_square h hj]
  exact sum_congr rfl fun i hi => (integral_fresh ((mem_range.mp hi).trans_le hj)
    (innovation_lp h i).integrable_sq).symm

/-! ## First passage -/

private def before (U : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n)) (ε : ℝ) (i : ℕ) :=
  A i ∩ {v | ∀ k ≤ i, |martingale U A k v| < ε}

private lemma adapted_before (ε : ℝ) : Adapted U (before U A ε) where
  meas := h.meas
  bound := h.bound
  past := h.past
  measA i := by
    unfold before
    refine (h.measA i).inter ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt (martingale_meas h k).abs measurable_const
  pastA i v l hi g := by
    simp only [before, mem_inter_iff, mem_ofPred_eq, h.pastA _ v l hi g]
    exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by
      rw [martingale_past h v l g (hk.trans hi)]

private lemma stopped_le (i : ℕ) (ε : ℝ) :
    (∫ v, innovation U (before U A ε) i v ^ 2 ∂pilotLawMeasure d n) ≤
      ∫ v, innovation U A i v ^ 2 ∂pilotLawMeasure d n := by
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (innovation_lp h i).integrable_sq
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : v ∈ before U A ε i
  · simp only [innovation, indicator_of_mem hv, indicator_of_mem hv.1, le_refl]
  dsimp only
  rw [innovation, indicator_of_notMem hv, zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

omit h in
private lemma stopped_large (v : Sample d n) (hv : ∃ k ≤ j, ε ≤ |martingale U A k v|) :
    ε ≤ |martingale U (before U A ε) j v| := by
  classical
  have hex : ∃ k, ε ≤ |martingale U A k v| := hv.imp fun _ h => h.2
  let k := Nat.find hex
  have hkj : k ≤ j := by
    obtain ⟨l, hl, h⟩ := hv
    exact (Nat.find_min' hex h).trans hl
  have he : martingale U (before U A ε) j v = martingale U A k v := by
    unfold martingale
    rw [← sum_range_add_sum_Ico _ hkj]
    have hzero : (∑ i ∈ Ico k j, innovation U (before U A ε) i v) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      exact indicator_of_notMem (fun h : v ∈ before U A ε i =>
        (Nat.find_spec hex).not_gt (h.2 k (mem_Ico.mp hi).1)) _
    rw [hzero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hpre : ∀ l ≤ i, |martingale U A l v| < ε :=
      fun _ hl => lt_of_not_ge (Nat.find_min hex (hl.trans_lt (mem_range.mp hi)))
    unfold innovation
    by_cases ha : v ∈ A i
    · rw [indicator_of_mem (show v ∈ before U A ε i from ⟨ha,hpre⟩), indicator_of_mem ha]
    rw [indicator_of_notMem (show v ∉ before U A ε i from fun hv => ha hv.1), indicator_of_notMem ha]
  rw [he]
  exact Nat.find_spec hex

private lemma cross_meas (j : ℕ) (ε : ℝ) :
    MeasurableSet {v | ∃ k ≤ j, ε ≤ |martingale U A k v|} := by
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (martingale_meas h k).abs)

/-- First-passage bound by the expected sum of the conditional variances.
Paper: Companion Proposition 8.3. -/
theorem martingale_max_centered (hj : j ≤ n) (hε : 0 < ε) :
    ε^2 * (pilotLawMeasure d n).real {v | ∃ k ≤ j, ε ≤ |martingale U A k v|} ≤
      ∑ i ∈ range j, ∫ v, fresh (fun w => innovation U A i w ^ 2) i v ∂pilotLawMeasure d n := by
  have ht := adapted_before h ε
  have hi := (martingale_lp ht j).integrable_sq
  have ha := cross_meas h j ε
  rw [← martingale_second h hj, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ ha]
  refine le_trans ?_ (show (∫ v, martingale U (before U A ε) j v ^ 2 ∂pilotLawMeasure d n) ≤ _
    from by
      rw [martingale_square ht hj, martingale_square h hj]
      exact sum_le_sum fun i _ => stopped_le h i ε)
  refine integral_mono ((integrable_const _).indicator ha) hi (fun v => ?_)
  by_cases hv : ∃ k ≤ j, ε ≤ |martingale U A k v|
  · rw [indicator_of_mem (show v ∈ {v | ∃ k ≤ j, ε ≤ |martingale U A k v|} from hv), ← sq_abs]
    simpa [abs_of_pos hε] using pow_le_pow_left₀ hε.le (stopped_large v hv) 2
  rw [indicator_of_notMem (show v ∉ {v | ∃ k ≤ j, ε ≤ |martingale U A k v|} from hv)]
  exact sq_nonneg _

/-- It suffices to bound the second moment of the uncentered change.
Paper: Companion Proposition 8.3. -/
theorem martingale_max (hj : j ≤ n) (hε : 0 < ε) :
    ε^2 * (pilotLawMeasure d n).real {v | ∃ k ≤ j, ε ≤ |martingale U A k v|} ≤
      ∑ i ∈ range j, ∫ v, ((A i).indicator (fun w => U (i+1) w - U i w) v)^2
        ∂pilotLawMeasure d n := by
  have hm := martingale_max_centered h hj hε
  rw [← martingale_second h hj, martingale_square h hj] at hm
  exact hm.trans (sum_le_sum fun i hi => innovation_le h ⟨i,(mem_range.mp hi).trans_le hj⟩)

end Finite

/-! ## Uniform smallness on the quadratic time scale -/

lemma increment_second_le (h : Adapted U A) {i : ℕ} (hi : i < n)
    {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ v ∈ A i, fresh (fun w => (U (i+1) w - U i w)^2) i v ≤ b) :
    (∫ v, ((A i).indicator (fun w => U (i+1) w - U i w) v)^2 ∂pilotLawMeasure d n) ≤ b := by
  rw [← integral_fresh hi (increment_lp h i).integrable_sq]
  refine le_trans (integral_mono_of_nonneg ?_ (integrable_const b) ?_) (by simp)
  · refine .of_forall fun v => ?_
    simp only [Pi.zero_apply, fresh, dite_eq_left hi]
    exact integral_nonneg fun _ => sq_nonneg _
  · refine .of_forall fun v => ?_
    by_cases hv : v ∈ A i
    · specialize hm v hv
      simp only [fresh, dite_eq_left hi] at hm ⊢
      simpa only [indicator_of_mem ((h.pastA i v ⟨i,hi⟩ le_rfl _).mpr hv)] using hm
    simp only [fresh, dite_eq_left hi, indicator_of_notMem (mt (h.pastA i v ⟨i,hi⟩ le_rfl _).mp hv),
      zero_pow (by decide : 2 ≠ 0), integral_zero]
    exact hb

section Limit

variable {n j : ℕ → ℕ} {U : ∀ d, ℕ → Sample d (n d) → ℝ}
  {A : ∀ d, ℕ → Set (Sample d (n d))}

private lemma scale_limit {b : ℕ → ℝ}
    (hmax : ∀ᶠ d in atTop, ∀ t > 0,
      t^2 * (pilotLawMeasure d (n d)).real {v | ∃ k ≤ j d, t ≤ |martingale (U d) (A d) k v|} ≤ b d)
    (hsmall : Tendsto (fun d => b d / (d:ℝ)^4) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ k ≤ j d, ε ≤ |martingale (U d) (A d) k v / (d:ℝ)^2|}) atTop (𝓝 0) := by
  have ht := hsmall.div_const (ε^2)
  rw [zero_div] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [hmax, eventually_gt_atTop (0:ℕ)] with d hm hd
  have he : 0 < (d:ℝ)^2 := by positivity
  have hset : {v | ∃ k ≤ j d, ε ≤ |martingale (U d) (A d) k v / (d:ℝ)^2|} =
      {v | ∃ k ≤ j d, ε * (d:ℝ)^2 ≤ |martingale (U d) (A d) k v|} := by
    ext v
    simp only [mem_ofPred_eq, abs_div, abs_of_pos he, le_div_iff₀ he]
  rw [hset, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  specialize hm (ε * (d:ℝ)^2) (by positivity)
  apply le_trans _ hm
  exact le_of_eq (by ring)

/-- A bound on the sum of expected conditional variances suffices for
uniform control of the scaled martingale.
Paper: Companion Proposition 8.3. -/
theorem martingale_small_of_variances
    (h : ∀ᶠ d in atTop, Adapted (U d) (A d)) (hj : ∀ᶠ d in atTop, j d ≤ n d)
    (hsmall : Tendsto (fun d => (∑ i ∈ range (j d), ∫ v,
      fresh (fun w => innovation (U d) (A d) i w ^ 2) i v ∂pilotLawMeasure d (n d)) / (d:ℝ)^4)
      atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ k ≤ j d, ε ≤ |martingale (U d) (A d) k v / (d:ℝ)^2|}) atTop (𝓝 0) := by
  refine scale_limit ?_ hsmall ε hε
  filter_upwards [h, hj] with d hd hdj using fun _ ht => martingale_max_centered hd hdj ht

/-- One may instead bound the integrated second moments before centering.
Paper: Companion Proposition 8.3. -/
theorem martingale_small_of_sum
    (h : ∀ᶠ d in atTop, Adapted (U d) (A d)) (hj : ∀ᶠ d in atTop, j d ≤ n d)
    (hsmall : Tendsto (fun d => (∑ i ∈ range (j d), ∫ v,
      ((A d i).indicator (fun w => U d (i+1) w - U d i w) v)^2 ∂pilotLawMeasure d (n d)) /
      (d:ℝ)^4) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ k ≤ j d, ε ≤ |martingale (U d) (A d) k v / (d:ℝ)^2|}) atTop (𝓝 0) := by
  refine scale_limit ?_ hsmall ε hε
  filter_upwards [h, hj] with d hd hdj using fun _ ht => martingale_max hd hdj ht

/-- A uniform o(d²) conditional second moment per surviving cut yields a
vanishing scaled martingale maximum on any O(d²) interval.
Paper: Companion Proposition 8.3. -/
theorem martingale_small {C : ℝ} {b : ℕ → ℝ}
    (h : ∀ᶠ d in atTop, Adapted (U d) (A d))
    (hj : ∀ᶠ d in atTop, j d ≤ n d ∧ (j d : ℝ) ≤ C * (d:ℝ)^2)
    (hb : ∀ᶠ d in atTop, 0 ≤ b d ∧ ∀ i < j d, ∀ v ∈ A d i,
      fresh (fun w => (U d (i+1) w - U d i w)^2) i v ≤ b d)
    (hsmall : Tendsto (fun d => b d / (d:ℝ)^2) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ∃ k ≤ j d, ε ≤ |martingale (U d) (A d) k v / (d:ℝ)^2|}) atTop (𝓝 0) := by
  refine martingale_small_of_sum h (hj.mono fun _ h => h.1) ?_ ε hε
  have ht := hsmall.const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun d => div_nonneg
    (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)) ?_ ht
  filter_upwards [h,hj,hb,eventually_gt_atTop (0:ℕ)] with d hd hn he hpos
  have hk : (∑ i ∈ range (j d), ∫ v, ((A d i).indicator
      (fun w => U d (i+1) w - U d i w) v)^2 ∂pilotLawMeasure d (n d)) ≤
      ∑ _i ∈ range (j d), b d := sum_le_sum fun i hi =>
    increment_second_le hd ((mem_range.mp hi).trans_le hn.1) he.1 (he.2 i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hk
  apply (div_le_div_of_nonneg_right (hk.trans (mul_le_mul_of_nonneg_right hn.2 he.1))
    (by positivity : 0 ≤ (d:ℝ)^4)).trans_eq
  field_simp

end Limit
end EllipsoidFitting.CriticalCLT.Covariance
