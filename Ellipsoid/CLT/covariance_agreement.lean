import Ellipsoid.CLT.covariance_max

/-! # Agreement of the two centered loss sums

In the common interval the decrease in the probe variance bounds the
accumulated variance of the loss difference, up to a deterministic error.
Afterwards each remaining row has its own variance bound. Orthogonality
and a negligible probability of early stopping give agreement on scale d.
-/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Covariance
open CenteredLoss PilotWidth

/-! ## Transport up to the common cutoff and the remaining rows -/

/-- The process `U` tracks the difference between two cumulative losses,
with zero increments for a finished system. On survival `A`, `C` is the
variance of the difference of probe energies. Both comparisons use the
same unscaled error bounds `e`. The first follows by dropping the term
`-4(1-q)²` in the transport identity.
Paper: Companion Proposition 8.3. -/
structure Agreement {d n : ℕ} (U C : ℕ → Sample d n → ℝ) (A : ℕ → Set (Sample d n))
    (j m : ℕ) (e : ℕ → ℝ) : Prop where
  adapted : Adapted U A
  hj : j ≤ m
  hm : m ≤ n
  integrable : ∀ i ≤ j, Integrable (C i) (pilotLawMeasure d n)
  nonneg : ∀ i ≤ j, ∀ v, 0 ≤ C i v
  budget : ∀ i < m, 0 ≤ e i
  frozen : ∀ i < j, ∀ v ∉ A i, C (i+1) v = C i v
  drift : ∀ i < j, ∀ v ∈ A i,
    fresh (C (i+1)) i v - C i v + fresh (fun w => innovation U A i w ^ 2) i v ≤ e i
  tail : ∀ i, j ≤ i → i < m → ∀ v ∈ A i, fresh (fun w => innovation U A i w ^ 2) i v ≤ e i

section Finite

variable {d n j m : ℕ} {U C : ℕ → Sample d n → ℝ} {A : ℕ → Set (Sample d n)}
  {e : ℕ → ℝ}

open private RowVariation.redraw from Ellipsoid.CLT.row_gaussian

lemma integrable_fresh {F : Sample d n → ℝ} {i : ℕ} (hi : i < n)
    (h : Integrable F (pilotLawMeasure d n)) :
    Integrable (fresh F i) (pilotLawMeasure d n) := by
  have ht := RowVariation.redraw d (⟨i,hi⟩ : Fin n)
  simp only [show fresh F i = fun v =>
    ∫ g, F (Function.update v ⟨i,hi⟩ g) ∂standardPointLaw d by
      ext v; simp only [fresh, dite_eq_left hi]]
  exact (ht.integrable_comp_of_integrable h).integral_prod_left

private lemma variance_zero (h : Adapted U A) {i : ℕ} (hi : i < n) {v : Sample d n}
    (hv : v ∉ A i) : fresh (fun w => innovation U A i w ^ 2) i v = 0 := by
  simp only [fresh, dite_eq_left hi, innovation,
    indicator_of_notMem (mt (h.pastA i v ⟨i,hi⟩ le_rfl _).mp hv),
    zero_pow (by decide : 2 ≠ 0), integral_zero]

namespace Agreement

variable (h : Agreement U C A j m e)
include h

private lemma step {i : ℕ} (hi : i < j) :
    ((∫ v, C (i+1) v ∂pilotLawMeasure d n) - (∫ v, C i v ∂pilotLawMeasure d n)) +
        (∫ v, fresh (fun w => innovation U A i w ^ 2) i v ∂pilotLawMeasure d n) ≤ e i := by
  have h₀ := h.integrable i hi.le
  have h₁ := h.integrable (i+1) hi
  have ha := h.adapted.measA i
  have hn := (hi.trans_le h.hj).trans_le h.hm
  have he : (∫ v, C (i+1) v ∂pilotLawMeasure d n) - (∫ v, C i v ∂pilotLawMeasure d n) =
      (∫ v, fresh ((A i).indicator (C (i+1))) i v ∂pilotLawMeasure d n) -
        (∫ v, (A i).indicator (C i) v ∂pilotLawMeasure d n) := by
    rw [integral_fresh hn (h₁.indicator ha), ← integral_sub h₁ h₀,
      ← integral_sub (h₁.indicator ha) (h₀.indicator ha)]
    refine integral_congr_ae (.of_forall fun v => ?_)
    by_cases hv : v ∈ A i
    · simp only [indicator_of_mem hv]
    simp only [indicator_of_notMem hv, h.frozen i hi v hv, sub_self]
  rw [he, ← integral_sub (integrable_fresh hn (h₁.indicator ha)) (h₀.indicator ha),
    ← integral_add ((integrable_fresh hn (h₁.indicator ha)).sub' (h₀.indicator ha))
      (integrable_fresh hn (innovation_lp h.adapted i).integrable_sq)]
  refine le_trans (integral_mono
    (((integrable_fresh hn (h₁.indicator ha)).sub' (h₀.indicator ha)).fun_add
      (integrable_fresh hn (innovation_lp h.adapted i).integrable_sq))
    (integrable_const (e i)) ?_) (by simp)
  intro v
  by_cases hv : v ∈ A i
  · simpa only [fresh, dite_eq_left hn, indicator_of_mem hv,
      indicator_of_mem ((h.adapted.pastA i v ⟨i,hn⟩ le_rfl _).mpr hv)]
      using h.drift i hi v hv
  dsimp only
  rw [variance_zero h.adapted hn hv, indicator_of_notMem hv]
  simp only [fresh, dite_eq_left hn,
    indicator_of_notMem (mt (h.adapted.pastA i v ⟨i,hn⟩ le_rfl _).mp hv),
    integral_zero, sub_zero, add_zero]
  exact h.budget i (hi.trans_le h.hj)

private lemma tail_step {i : ℕ} (hi : j ≤ i) (him : i < m) :
    (∫ v, fresh (fun w => innovation U A i w ^ 2) i v ∂pilotLawMeasure d n) ≤ e i := by
  have hn := him.trans_le h.hm
  refine le_trans (integral_mono
    (integrable_fresh hn (innovation_lp h.adapted i).integrable_sq)
    (integrable_const (e i)) ?_) (by simp)
  intro v
  by_cases hv : v ∈ A i
  · exact h.tail i hi him v hv
  exact (variance_zero h.adapted hn hv).le.trans (h.budget i him)

/-- Telescoping the expected transport inequality and adding the last
few rows controls the terminal second moment on the whole interval.
Paper: Companion Proposition 8.3. -/
theorem second :
    (∫ v, martingale U A m v ^ 2 ∂pilotLawMeasure d n) ≤
      (∫ v, C 0 v ∂pilotLawMeasure d n) + ∑ i ∈ range m, e i := by
  have ht := sum_le_sum (s := range j) fun i hi => h.step (mem_range.mp hi)
  rw [sum_add_distrib, sum_range_sub (fun i => ∫ v, C i v ∂pilotLawMeasure d n)] at ht
  rw [martingale_second h.adapted h.hm, ← sum_range_add_sum_Ico _ h.hj,
    ← sum_range_add_sum_Ico e h.hj, ← add_assoc]
  refine add_le_add ?_ (sum_le_sum fun i hi => h.tail_step (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have hnn : 0 ≤ ∫ v, C j v ∂pilotLawMeasure d n := integral_nonneg (h.nonneg j le_rfl)
  linarith only [ht, hnn]

/-- Chebyshev bound at the natural scale d. -/
theorem probability (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    (pilotLawMeasure d n).real {v | ε ≤ |martingale U A m v / d|} ≤
      ((∫ v, C 0 v ∂pilotLawMeasure d n) + ∑ i ∈ range m, e i) / (d:ℝ)^2 / ε^2 := by
  have hm := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (martingale_lp h.adapted m).integrable_sq ((ε * d)^2)).trans h.second
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  apply le_trans _ hm
  have he : {v | ε ≤ |martingale U A m v / d|} =
      {v | (ε * d)^2 ≤ martingale U A m v ^ 2} := by
    ext v
    simp only [mem_ofPred_eq, abs_div, Nat.abs_cast,
      le_div_iff₀ (by positivity : 0 < (d:ℝ)), sq_le_sq, abs_of_pos (by positivity : 0 < ε * d)]
  rw [he]
  exact le_of_eq (by ring)

end Agreement

lemma martingale_div_eq_total (m : ℕ) (v : Sample d n) :
    martingale U A m v / d = total (stoppedX U A) m v := by
  rw [martingale, total, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases hv : v ∈ A i <;> simp [innovation, stoppedX, hv]

lemma martingale_unstop {v : Sample d n} (hv : ∀ i < m, v ∈ A i) :
    martingale U (fun _ => Set.univ) m v = martingale U A m v := by
  unfold martingale
  refine sum_congr rfl fun i hi => ?_
  simp only [innovation, indicator_of_mem (hv i (mem_range.mp hi)), mem_univ, indicator_of_mem]

/-! ## Connecting fresh row variances and the centered sums -/

open ProbabilityTheory

private lemma row_integrable (h : Adapted U A) (i : Fin n) (v : Sample d n) :
    Integrable (fun g =>
      U (i.val+1) (Function.update v i g) - U i.val (Function.update v i g))
      (standardPointLaw d) := by
  obtain ⟨K,hK⟩ := h.bound (i.val+1)
  obtain ⟨L,hL⟩ := h.bound i.val
  have hm : Measurable (fun g : Fin d → ℝ => Function.update v i g) := by fun_prop
  refine Integrable.of_bound
    ((((h.meas _).sub (h.meas _)).comp hm).aestronglyMeasurable) (K+L) (.of_forall fun g => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (hK _) (hL _))

/-- On a surviving row, the conditional second moment of the innovation
is the variance of the uncentered change over the fresh draw. -/
lemma fresh_innovation_variance (h : Adapted U A) (i : Fin n) {v : Sample d n}
    (hv : v ∈ A i.val) :
    fresh (fun w => innovation U A i.val w ^ 2) i.val v =
      Var[fun g => U (i.val+1) (Function.update v i g) - U i.val v; standardPointLaw d] := by
  have hm : Measurable (fun g : Fin d → ℝ => Function.update v i g) := by fun_prop
  have hm' : Measurable (fun g => U (i.val+1) (Function.update v i g) - U i.val v) :=
    ((h.meas _).comp hm).sub_const _
  rw [variance_eq_integral hm'.aemeasurable]
  simp only [fresh, dite_eq_left i.isLt, innovation,
    indicator_of_mem ((h.pastA i.val v i le_rfl _).mpr hv), h.past_drift i.val v i le_rfl,
    h.past i.val v i le_rfl]
  simp only [drift, fresh, dite_eq_left i.isLt, h.past i.val v i le_rfl]

variable {V : ℕ → Sample d n → ℝ}

lemma adapted_sub (hu : Adapted U A) (hv : Adapted V A) : Adapted (U - V) A where
  meas i := (hu.meas i).sub (hv.meas i)
  bound i := by
    obtain ⟨K,hK⟩ := hu.bound i
    obtain ⟨L,hL⟩ := hv.bound i
    exact ⟨K+L, fun v => (abs_sub _ _).trans (add_le_add (hK v) (hL v))⟩
  past l v i hl g := by simp only [Pi.sub_apply, hu.past l v i hl, hv.past l v i hl]
  measA := hu.measA
  pastA := hu.pastA

private lemma drift_sub (hu : Adapted U A) (hv : Adapted V A) (i : Fin n) (v : Sample d n) :
    drift (U - V) i.val v = drift U i.val v - drift V i.val v := by
  simp only [drift, fresh, dite_eq_left i.isLt, Pi.sub_apply]
  rw [← integral_sub (row_integrable hu i v) (row_integrable hv i v)]
  exact integral_congr_ae (.of_forall fun _ => sub_sub_sub_comm _ _ _ _)

/-- The scaled martingale for the difference of two processes is exactly
the difference between their centered sums. -/
lemma martingale_sub_div (hu : Adapted U A) (hv : Adapted V A) (hm : m ≤ n) (v : Sample d n) :
    martingale (U - V) A m v / d =
      total (stoppedX U A) m v - total (stoppedX V A) m v := by
  rw [← martingale_div_eq_total, ← martingale_div_eq_total, ← sub_div]
  unfold martingale
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases ha : v ∈ A i
  · have he := drift_sub hu hv ⟨i,(mem_range.mp hi).trans_le hm⟩ v
    simp only [innovation, indicator_of_mem ha, Pi.sub_apply, he]
    ring
  simp only [innovation, indicator_of_notMem ha, sub_zero]

/-- Padding by a constant after the endpoint leaves a centered sum unchanged. -/
lemma total_stoppedX_end (hj : j ≤ m) (hf : ∀ i, j ≤ i → i < m → U (i+1) = U i)
    (v : Sample d n) :
    total (stoppedX U A) m v = total (stoppedX U A) j v := by
  unfold total
  rw [← sum_range_add_sum_Ico _ hj, add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  have he := hf i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  have hd : drift U i v = 0 := by
    unfold drift fresh
    split <;> simp [he]
  by_cases hv : v ∈ A i <;> simp [stoppedX, hv, he, hd]

private lemma adapted_univ (h : Adapted U A) : Adapted U (fun _ => Set.univ) where
  meas := h.meas
  bound := h.bound
  past := h.past
  measA _ := MeasurableSet.univ
  pastA _ _ _ _ _ := Iff.rfl

end Finite

/-! ## Agreement in probability -/

section Limit

variable {n j m : ℕ → ℕ} {U C : ∀ d, ℕ → Sample d (n d) → ℝ}
  {A : ∀ d, ℕ → Set (Sample d (n d))} {e : ℕ → ℕ → ℝ}
  (h : ∀ᶠ d in atTop, Agreement (U d) (C d) (A d) (j d) (m d) (e d))
  (hsmall : Tendsto (fun d => ((∫ v, C d 0 v ∂pilotLawMeasure d (n d)) +
    ∑ i ∈ range (m d), e d i) / (d:ℝ)^2) atTop (𝓝 0))

include h hsmall

/-- The two centered loss sums through the respective endpoints differ
by oₚ(d) after stopping.
Paper: Companion Proposition 8.3. -/
theorem agreement (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |martingale (U d) (A d) (m d) v / d|}) atTop (𝓝 0) := by
  have ht := hsmall.div_const (ε^2)
  rw [zero_div] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with d ha hd using ha.probability hd hε

/-- Negligible early stopping gives the same conclusion for the two
original sums.
Paper: Companion Proposition 8.3. -/
theorem agreement_unstopped (hexit : Tendsto (fun d =>
    (pilotLawMeasure d (n d)).real {v | ∃ i < m d, v ∉ A d i}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |martingale (U d) (fun _ => Set.univ) (m d) v / d|}) atTop (𝓝 0) := by
  have ht := hexit.add (agreement h hsmall ε hε)
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun d =>
    le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ht
  intro v hv
  refine or_iff_not_imp_left.mpr fun hgood => ?_
  have hs : ∀ i < m d, v ∈ A d i := fun i hi =>
    by_contra fun hn => hgood ⟨i, hi, hn⟩
  simpa only [mem_ofPred_eq, martingale_unstop (U := U d) hs] using hv

omit h in
/-- Agreement of the original centered sums, each at its own endpoint.
Extend a finished process by constant values until the last row.
Paper: Companion Proposition 8.3. -/
theorem centered_agreement {V : ∀ d, ℕ → Sample d (n d) → ℝ} {p q : ℕ → ℕ}
    (hu : ∀ᶠ d in atTop, Adapted (U d) (A d) ∧ p d ≤ m d ∧
      ∀ i, p d ≤ i → i < m d → U d (i+1) = U d i)
    (hv : ∀ᶠ d in atTop, Adapted (V d) (A d) ∧ q d ≤ m d ∧
      ∀ i, q d ≤ i → i < m d → V d (i+1) = V d i)
    (ha : ∀ᶠ d in atTop, Agreement (U d - V d) (C d) (A d) (j d) (m d) (e d))
    (hexit : Tendsto (fun d =>
      (pilotLawMeasure d (n d)).real {v | ∃ i < m d, v ∉ A d i}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (n d)).real
      {v | ε ≤ |total (stoppedX (U d) (fun _ => Set.univ)) (p d) v -
        total (stoppedX (V d) (fun _ => Set.univ)) (q d) v|}) atTop (𝓝 0) := by
  refine (agreement_unstopped (U := fun d => U d - V d) ha hsmall hexit ε hε).congr' ?_
  filter_upwards [hu,hv,ha] with d h₁ h₂ hd
  simp only [martingale_sub_div (adapted_univ h₁.1) (adapted_univ h₂.1) hd.hm,
    total_stoppedX_end h₁.2.1 h₁.2.2, total_stoppedX_end h₂.2.1 h₂.2.2]

end Limit
end EllipsoidFitting.CriticalCLT.Covariance
