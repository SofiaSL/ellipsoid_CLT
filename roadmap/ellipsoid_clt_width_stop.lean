import roadmap.ellipsoid_clt_row_second
import roadmap.ellipsoid_clt_section_characteristic

/-!
# Stopping the pilot width using the first two moments of a fresh row

Square the discrepancy from the deterministic dimension path and telescope
up to its first exit. On each surviving history the cross term costs at most
twice the allowed width times the absolute bias. This controls the maximum
over the pilot without requiring independent increments.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth

section General

variable {Ω : Type*} [MeasurableSpace Ω] (U : ℕ → Ω → ℝ) (j : ℕ) (B : ℝ)

open Classical in
def stop (v : Ω) : ℕ :=
  Nat.find (show ∃ k, j ≤ k ∨ B < |U k v| from ⟨j,Or.inl le_rfl⟩)

omit [MeasurableSpace Ω] in
theorem alive (v : Ω) (l : ℕ) :
    l < stop U j B v ↔ l < j ∧ ∀ i ≤ l, |U i v| ≤ B := by
  classical
  unfold stop
  rw [Nat.lt_find_iff]
  simp only [not_or, not_le, not_lt]
  exact ⟨fun h => ⟨(h l le_rfl).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨hi.trans_lt h.1, h.2 i hi⟩⟩

theorem measurable_stop (hm : ∀ l, Measurable (U l)) : Measurable (stop U j B) := by
  apply measurable_of_Ioi
  intro l
  change MeasurableSet {v | l < stop U j B v}
  simp_rw [alive]
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_le (hm i).abs measurable_const)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem exit_bound (hm : ∀ l, Measurable (U l)) (hi : ∀ l, Integrable (fun v => U l v ^ 2) μ)
    (hB : 0 ≤ B) (b : ℕ → ℝ)
    (hs : ∀ l < j, (∫ v in {v | l < stop U j B v}, U (l+1) v ^ 2 - U l v ^ 2 ∂μ) ≤ b l) :
    B^2 * μ.real {v | stop U j B v < j} ≤ (∫ v, U 0 v ^ 2 ∂μ) + ∑ l ∈ Finset.range j, b l := by
  let τ := stop U j B
  let D (l : ℕ) := {v | l < τ v}.indicator (fun v => U (l+1) v ^ 2 - U l v ^ 2)
  have ht : Measurable τ := measurable_stop U j B hm
  have hd (l : ℕ) : Integrable (D l) μ :=
    ((hi (l+1)).sub' (hi l)).indicator (measurableSet_lt measurable_const ht)
  let A := {v | τ v < j}
  have ha : MeasurableSet A := measurableSet_lt ht measurable_const
  have htel (v : Ω) : U 0 v ^ 2 + ∑ l ∈ Finset.range j, D l v = U (min j (τ v)) v ^ 2 := by
    have he (l) : D l v = U (min (l+1) (τ v)) v ^ 2 - U (min l (τ v)) v ^ 2 := by
      by_cases hl : l < τ v
      · simp [D, hl, min_eq_left hl.le]
      · simp [D, hl, min_eq_right (le_of_not_gt hl), min_eq_right (show τ v ≤ l+1 by omega)]
    simp_rw [he, Finset.sum_range_sub (fun k => U (min k (τ v)) v ^ 2) j, Nat.zero_min]
    ring
  have hpt (v : Ω) : A.indicator (fun _ => B^2) v ≤ U 0 v ^ 2 + ∑ l ∈ Finset.range j, D l v := by
    rw [htel]
    by_cases hv : v ∈ A
    · rw [indicator_of_mem hv, min_eq_right (le_of_lt (show τ v < j from hv))]
      have hx : j ≤ τ v ∨ B < |U (τ v) v| := by
        classical
        exact Nat.find_spec (show ∃ k, j ≤ k ∨ B < |U k v| from ⟨j,Or.inl le_rfl⟩)
      rw [← sq_abs (U (τ v) v)]
      exact pow_le_pow_left₀ hB (hx.resolve_left (not_le.mpr hv)).le 2
    · rw [indicator_of_notMem hv]; exact sq_nonneg _
  have hsum := integrable_finsetSum (Finset.range j) fun l _ => hd l
  have h := integral_mono (μ := μ) ((integrable_const (B^2)).indicator ha) ((hi 0).add hsum) hpt
  simp only [Pi.add_apply] at h
  rw [integral_indicator_const _ ha, smul_eq_mul, mul_comm, integral_add (hi 0) hsum,
    integral_finsetSum _ (fun l _ => hd l)] at h
  refine h.trans (add_le_add_right (Finset.sum_le_sum fun l hl => ?_) _)
  unfold D
  rw [integral_indicator (measurableSet_lt measurable_const ht)]
  exact hs l (Finset.mem_range.mp hl)

end General

open TighterWindow
variable {d m : ℕ}

def offset (l : ℕ) (v : Fin m → Fin d → ℝ) :=
  (prefixCone v l).dimension - (haarCenter d - l)

def increment (K : SectionCone (MatE d)) (g : Fin d → ℝ) :=
  (K.cut (ofMat (pilotRowDirection g))).dimension - K.dimension + 1

theorem offset_measurable (l : ℕ) : Measurable (offset (m := m) (d := d) l) := by
  unfold offset
  simp_rw [prefixCone_dimension]
  exact ((measurable_prefixIntegrand d m l).stronglyMeasurable.integral_prod_right'
    (ν := rowNoiseLaw d)).measurable.sub measurable_const

theorem offset_update (l : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin m) (hl : l ≤ i.val)
    (g : Fin d → ℝ) : offset l (Function.update v i g) = offset l v := by
  have he : prefixCone (Function.update v i g) l = prefixCone v l := by
    apply SetLike.ext
    intro x
    simp only [mem_prefixCone, InSectionCone]
    have h (j : Fin m) (hj : j.val < l) : Function.update v i g j = v j :=
      Function.update_of_ne (show j ≠ i from (ne_of_lt (hj.trans_le hl)).imp (congrArg Fin.val)) _ _
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]
  rw [offset, offset, he]

theorem alive_update (B : ℝ) (j : ℕ) (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ) :
    i.val < stop offset j B (Function.update v i g) ↔ i.val < stop offset j B v := by
  rw [alive, alive]
  exact and_congr_right fun _ => forall_congr' fun l => forall_congr' fun hl => by
    rw [offset_update l v i hl]

theorem fresh_increment (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i : Fin m) (g : Fin d → ℝ) :
    offset (i.val+1) (Function.update v i g) - offset i.val v =
      increment (prefixCone v i.val) g := by
  rw [offset, offset, prefixCone_succ hd, prefixCone_update, Function.update_self, increment]
  push_cast
  ring

private def upper (d l : ℕ) := (∫ g, ‖g‖^2 ∂stdGaussian (MatE d)) + |haarCenter d - l|

private theorem offset_bound (l : ℕ) (v : Fin m → Fin d → ℝ) :
    |offset l v| ≤ upper d l := by
  let K := prefixCone v l
  have hi : Integrable (fun g => ‖g‖^2) (stdGaussian (MatE d)) :=
    IsGaussian.memLp_two_id.norm.integrable_sq
  have hu : K.dimension ≤ ∫ g, ‖g‖^2 ∂stdGaussian (MatE d) :=
    integral_mono_of_nonneg (.of_forall K.energy_nonneg) hi (.of_forall K.energy_le)
  have hn : 0 ≤ K.dimension := integral_nonneg K.energy_nonneg
  exact (abs_sub _ _).trans (add_le_add_left
    ((abs_of_nonneg hn).le.trans hu) _)

private theorem square_integrable (l : ℕ) :
    Integrable (fun v => offset l v ^ 2) (pilotLawMeasure d m) := by
  have h : MemLp (offset l) 2 (pilotLawMeasure d m) :=
    MemLp.of_bound (offset_measurable _).aestronglyMeasurable (upper d l)
      (.of_forall fun v => offset_bound l v)
  exact h.integrable_sq

private theorem increment_memLp (hd : 0 < d) (i : Fin m) (v : Fin m → Fin d → ℝ) :
    MemLp (increment (prefixCone v i.val)) 2 (standardPointLaw d) := by
  have he : increment (prefixCone v i.val) = fun g =>
      offset (i.val+1) (Function.update v i g) - offset i.val v :=
    funext fun g => (fresh_increment hd v i g).symm
  rw [he]
  have hm := offset_measurable (d := d) (m := m) (i.val+1)
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ((hm.comp (by fun_prop : Measurable (fun g => Function.update v i g))).sub measurable_const)) (upper d (i.val+1) + upper d i.val) ?_
  exact .of_forall fun g => (abs_sub _ _).trans (add_le_add
    (offset_bound (i.val+1) _) (offset_bound i.val _))

/-- Local bias and second-moment bounds for a fresh equation. -/
def MomentBounds (K : SectionCone (MatE d)) (a b : ℝ) : Prop :=
  |∫ g, increment K g ∂standardPointLaw d| ≤ a ∧
  (∫ g, increment K g ^ 2 ∂standardPointLaw d) ≤ b

private theorem square_increment (hd : 0 < d) (i : Fin m) (v : Fin m → Fin d → ℝ)
    {B a b : ℝ} (hu : |offset i.val v| ≤ B) (hb : MomentBounds (prefixCone v i.val) a b) :
    (∫ g, offset (i.val+1) (Function.update v i g) ^ 2 -
      offset i.val (Function.update v i g) ^ 2 ∂standardPointLaw d) ≤ 2*B*a+b := by
  let X := increment (prefixCone v i.val)
  have hx := increment_memLp hd i v
  have he (g) : offset (i.val+1) (Function.update v i g) ^ 2 -
      offset i.val (Function.update v i g) ^ 2 = 2*offset i.val v * X g + X g ^ 2 := by
    rw [offset_update _ _ _ le_rfl, ← sub_add_cancel (offset (i.val+1) (Function.update v i g))
      (offset i.val v), fresh_increment hd]
    unfold X
    ring
  simp_rw [he]
  rw [integral_add ((hx.integrable (by norm_num)).const_mul _) hx.integrable_sq,
    integral_const_mul]
  refine add_le_add ((le_abs_self _).trans ?_) hb.2
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hb.1 (abs_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans hu))

open private RowVariation.redraw from roadmap.ellipsoid_clt_row_gaussian

private theorem stopped_square (hd : 0 < d) (i : Fin m) {B a b : ℝ} {j : ℕ}
    (hb : 0 ≤ 2*B*a+b) (h : ∀ v : Fin m → Fin d → ℝ, i.val < stop offset j B v →
      MomentBounds (prefixCone v i.val) a b) :
    (∫ v in {v | i.val < stop offset j B v}, offset (i.val+1) v ^ 2 -
      offset i.val v ^ 2 ∂pilotLawMeasure d m) ≤ 2*B*a+b := by
  let A : Set (Fin m → Fin d → ℝ) := {v | i.val < stop offset j B v}
  let T := fun p : (Fin m → Fin d → ℝ) × (Fin d → ℝ) => Function.update p.1 i p.2
  let Y := A.indicator (fun v => offset (i.val+1) v ^ 2 - offset i.val v ^ 2)
  have ha : MeasurableSet A := measurableSet_lt measurable_const
    (measurable_stop _ _ _ offset_measurable)
  have hi : Integrable Y (pilotLawMeasure d m) :=
    ((square_integrable (i.val+1)).sub' (square_integrable i.val)).indicator ha
  have ht := RowVariation.redraw d i
  have hj := ht.integrable_comp_of_integrable hi
  rw [← integral_indicator ha]
  change (∫ v, Y v ∂pilotLawMeasure d m) ≤ _
  have he : (∫ p, (Y ∘ T) p ∂(pilotLawMeasure d m).prod (standardPointLaw d)) =
      ∫ v, Y v ∂pilotLawMeasure d m := by
    simp only [Function.comp_apply]
    rw [← integral_map ht.measurable.aemeasurable
      (by rw [ht.map_eq]; exact hi.aestronglyMeasurable), ht.map_eq]
  rw [← he, integral_prod _ hj]
  apply le_trans (integral_mono hj.integral_prod_left (integrable_const (2*B*a+b)) ?_)
    (by simp)
  intro v
  have hh (g : Fin d → ℝ) : Function.update v i g ∈ A ↔ v ∈ A := alive_update B j v i g
  simp only [Function.comp_apply, Y]
  by_cases hv : v ∈ A
  · have he (g : Fin d → ℝ) : A.indicator (fun v => offset (i.val+1) v ^ 2 - offset i.val v ^ 2)
        (Function.update v i g) = offset (i.val+1) (Function.update v i g) ^ 2 -
          offset i.val (Function.update v i g) ^ 2 := indicator_of_mem ((hh g).mpr hv) _
    simp_rw [he]
    exact square_increment hd i v (((alive _ _ _ _ _).mp hv).2 _ le_rfl) (h v hv)
  · simp_rw [show ∀ g, A.indicator (fun v => offset (i.val+1) v ^ 2 - offset i.val v ^ 2)
        (Function.update v i g) = 0 from fun g => indicator_of_notMem (mt (hh g).mp hv) _]
    simpa using hb

/-- A finite-sample first-exit inequality from local moments. -/
theorem stop_bound (hd : 0 < d) (j : ℕ) (hj : j ≤ m) (B : ℝ) (hB : 0 ≤ B)
    (a b : ℕ → ℝ) (h₀ : ∀ v : Fin m → Fin d → ℝ, |offset 0 v| ≤ 1)
    (ha : ∀ l < j, 0 ≤ a l) (hb : ∀ l < j, 0 ≤ b l)
    (h : ∀ l < j, ∀ v : Fin m → Fin d → ℝ, |offset l v| ≤ B →
      MomentBounds (prefixCone v l) (a l) (b l)) :
    B^2 * (pilotLawMeasure d m).real {v | stop offset j B v < j} ≤
      1 + 2*B*(∑ l ∈ Finset.range j, a l) + ∑ l ∈ Finset.range j, b l := by
  have h0 : (∫ v, offset 0 v ^ 2 ∂pilotLawMeasure d m) ≤ 1 := by
    have hle := integral_mono (square_integrable 0) (integrable_const (μ := pilotLawMeasure d m)
      (1:ℝ)) (fun v => by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h₀ v) 2)
    simpa using hle
  have he (l : ℕ) (hl : l < j) :
      (∫ v in {v | l < stop offset j B v}, offset (l+1) v ^ 2 - offset l v ^ 2
        ∂pilotLawMeasure d m) ≤ 2*B*a l+b l := by
    let i : Fin m := ⟨l,hl.trans_le hj⟩
    apply stopped_square hd i (add_nonneg
      (mul_nonneg (by positivity) (ha l hl)) (hb l hl))
    exact fun v hv => h l hl v (((alive _ _ _ _ _).mp hv).2 _ le_rfl)
  have ht := exit_bound offset j B (pilotLawMeasure d m) offset_measurable square_integrable hB
    (fun l => 2*B*a l+b l) he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc] at ht
  exact ht.trans (by gcongr)

/-- Harmonic envelope for estimates singular near the end of the pilot.
The summand is indexed by the number of rows left in the full sample. -/
theorem remaining_sum (j m : ℕ) (hj : j ≤ m) :
    ∑ l ∈ Finset.range j, 1 / ((m-l:ℕ):ℝ) ≤ 2 * Real.log ((m:ℝ)+1) := by
  let f (i : ℕ) := 2 * Real.log (((m-i:ℕ):ℝ)+1)
  have hp (l : ℕ) (hl : l ∈ Finset.range j) :
      1 / ((m-l:ℕ):ℝ) ≤ f l - f (l+1) := by
    have hm : l < m := (Finset.mem_range.mp hl).trans_le hj
    have he : ((m-(l+1):ℕ):ℝ)+1 = ((m-l:ℕ):ℝ) := by exact_mod_cast (by omega : m-(l+1)+1=m-l)
    let n : ℝ := ((m-l:ℕ):ℝ)
    have hn : 1 ≤ n := by unfold n; exact_mod_cast (by omega : 1 ≤ m-l)
    have hn' : 0 < n := by linarith
    have h := Real.log_le_sub_one_of_pos (show 0 < n/(n+1) by positivity)
    rw [Real.log_div hn'.ne' (by positivity)] at h
    unfold f
    rw [he]
    change 1/n ≤ 2 * Real.log (n+1) - 2 * Real.log n
    have hh : 1/n ≤ 2*(1-n/(n+1)) := by field_simp; linarith
    linarith
  apply (Finset.sum_le_sum hp).trans
  rw [Finset.sum_range_sub', show f 0 = 2 * Real.log ((m:ℝ)+1) by simp [f]]
  exact sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg (by simp)))

end EllipsoidFitting.CriticalCLT.PilotWidth
