import roadmap.ellipsoid_clt_separator_budget

/-!
# Selecting a sparse head of a normalized separator

The absolute mass bound on the exceptional set and the Euclidean bound
on its complement permit a single threshold. No iteration or uniform
inversion of the matrices on sparse supports is needed for this step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow BlockSampling

variable {d m : ℕ}

def cutoff (d : ℕ) : ℝ := 1 / (2 * d * √d * log d ^ 10000)

def headSet (d : ℕ) (w : Fin m → ℝ) := Finset.univ.filter (fun i => cutoff d < |w i|)

theorem cutoff_eq (d : ℕ) : cutoff d = 1 / (2 * d * √d * log d ^ 10000) := rfl
attribute [local irreducible] cutoff

theorem cutoff_le (hd : 0 < d) (hp : 1 ≤ log d) :
    cutoff d ≤ strength d / (d:ℝ)^2 := by
  have hl : 0 < log d := by linarith
  rw [cutoff_eq, strength]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [show (0:ℝ) ≤ d by positivity, mul_le_mul_of_nonneg_left
    (show 1 ≤ log d ^ 9996 from one_le_pow₀ hp) (show (0:ℝ) ≤ d by positivity)]

theorem mem_head {w : Fin m → ℝ} {i : Fin m} : i ∈ headSet d w ↔ cutoff d < |w i| := by
  simp only [headSet, Finset.mem_filter, Finset.mem_univ, true_and]
private theorem split_bound {w : Fin m → ℝ} (ht : 0 < cutoff d) :
    l1 (onI (headSet d w) w) ≤
      l1 (onI (exceptional d w) w) + sqSum (offI (exceptional d w) w) / cutoff d := by
  unfold l1 sqSum
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold onI offI
  by_cases hi : i ∈ headSet d w
  · have hx := mem_head.mp hi
    simp only [ite_eq_left hi]
    split
    · simp
    · simp only [abs_zero,zero_add]
      rw [le_div_iff₀ ht]
      exact (mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])
  · rw [ite_eq_right hi,abs_zero]
    positivity

private theorem split_norm {w : Fin m → ℝ} (hd : 0 < d) (hp : 1 ≤ log d) :
    l2 (offI (headSet d w) w) ≤ l2 (offI (exceptional d w) w) := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  unfold offI
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  next hi =>
    have hx : i ∉ exceptional d w := fun h =>
      hi (mem_head.mpr ((cutoff_le hd hp).trans_lt (Finset.mem_filter.mp h).2))
    rw [ite_eq_right hx]

private theorem split_mass_scalar {D p C : ℝ} (hD : 0 < D) (hp : 1 ≤ p) (hC : 0 < C) :
    C / (√D / p ^ 4) + (C / D)^2 / (1 / (2 * D * √D * p ^ 10000)) ≤
      (C+2*C^2) * p ^ 10000 / √D := by
  have hp' : 0 < p := by linarith
  rw [add_mul, add_div]
  apply add_le_add
  · rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (by decide)) hC.le) (by positivity)
  · apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hD.le]

theorem Spread.head_mass {C : ℝ} (hd : 0 < d) (hp : 1 ≤ log d) (hC : 0 < C)
    {v : Fin m → Fin d → ℝ} (hv : Spread v C) {w : Fin m → ℝ} (hw : Normalized v w) :
    l1 (onI (headSet d w) w) ≤ (C+2*C^2) * log d ^ 10000 / √d := by
  have hl : 0 < log d := by linarith
  have ht : 0 < cutoff d := by rw [cutoff_eq]; positivity
  obtain ⟨h1,h2⟩ := hv w hw
  have hs := pow_le_pow_left₀ (l2_nonneg _) h2 2
  rw [l2,Real.sq_sqrt (sqSum_nonneg _)] at hs
  exact (split_bound (w := w) ht).trans ((add_le_add h1
    (div_le_div_of_nonneg_right hs ht.le)).trans (by rw [cutoff_eq]; exact split_mass_scalar (by positivity) hp hC))

private theorem card_bound {D p C k : ℝ} (hd : 0 < D) (hp : 1 ≤ p) (hC : 2*C ≤ p^2)
    (hk : k * (1 / (2 * D * √D * p ^ 10000)) ≤ C * p ^ 10000 / √D) :
    k ≤ D * p ^ 20002 := by
  have hp' : 0 < p := by linarith
  field_simp at hk
  calc _ ≤ (2*C)*(D*p^20000) := by simpa only [mul_comm, mul_left_comm, mul_assoc] using hk
       _ ≤ p^2 * (D*p^20000) := mul_le_mul_of_nonneg_right hC (by positivity)
       _ = _ := by rw [mul_left_comm, ← pow_add]

theorem Spread.head_card {C : ℝ} (hd : 0 < d) (hp : 1 ≤ log d) (hC : 0 < C)
    (hs : 2*(C+2*C^2) ≤ log d ^ 2)
    {v : Fin m → Fin d → ℝ} (hv : Spread v C) {w : Fin m → ℝ} (hw : Normalized v w) :
    ((headSet d w).card:ℝ) ≤ d * log d ^ 20002 := by
  refine card_bound (by positivity) hp hs (le_trans ?_ (hv.head_mass hd hp hC hw))
  rw [← cutoff_eq]
  have he : l1 (onI (headSet d w) w) = ∑ i ∈ headSet d w, |w i| := by
    simp [l1,onI,headSet,Finset.sum_filter,apply_ite abs]
  rw [he,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun _ hi => (mem_head.mp hi).le)

theorem lower_norm {w : Fin m → ℝ} (hm : (m:ℝ) ≤ (d:ℝ)^2) (hw : l1 w = 1)
    {H : Finset (Fin m)} (hh : l1 (onI H w) ≤ 1/2) : 1/2 ≤ d * l2 (offI H w) := by
  have he : l1 w = l1 (onI H w) + l1 (offI H w) := by
    unfold l1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold onI offI
    split <;> simp
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1:ℝ))
    (fun i => |offI H w i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  change l1 (offI H w) ≤ √m * l2 (offI H w) at h
  exact le_trans (by linarith only [hw,he,hh]) (h.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity,hm⟩) (l2_nonneg _)))

/-- A sparse head and a normalized tail with the truncation required for comparison. -/
def Decomposed (d : ℕ) (C : ℝ) (w : Fin m → ℝ) : Prop :=
  ∃ (H : Finset (Fin m)) (r : ℝ) (z : Fin m → ℝ),
    (H.card:ℝ) ≤ d * log d ^ 20002 ∧ l1 (onI H w) ≤ 1 / log d ^ 2200 ∧
    0 < r ∧ r ≤ C/d ∧ (∀ i, offI H w i = r * z i) ∧ sqSum z = 1 ∧
    (∀ i ∈ H, z i = 0) ∧ ∀ i, |z i| ≤ 1 / (√d * log d ^ 10000)

theorem Spread.decomposed {C : ℝ} (hd : 0 < d) (hp : 2 ≤ log d) (hC : 0 < C)
    (hs : 2*(C+2*C^2) ≤ log d ^ 2)
    (hl : (C+2*C^2) * log d ^ 10000 / √d ≤ 1 / log d ^ 2200)
    (hm : (m:ℝ) ≤ (d:ℝ)^2) {v : Fin m → Fin d → ℝ} (hv : Spread v C)
    {w : Fin m → ℝ} (hw : Normalized v w) : Decomposed d C w := by
  have hp' : 1 ≤ log d := by linarith
  have hp0 : 0 < log d := by linarith
  let H := headSet d w
  let r := l2 (offI H w)
  let z (i) := offI H w i / r
  have hh : l1 (onI H w) ≤ 1 / log d ^ 2200 := (hv.head_mass hd hp' hC hw).trans hl
  have hu : 1 / log d ^ 2200 ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact hp.trans (le_self_pow₀ hp' (by decide))
  have hr : 1/2 ≤ d * r := lower_norm hm hw.1 (hh.trans hu)
  have hpos : 0 < r := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hr) (by positivity)
  refine ⟨H,r,z,hv.head_card hd hp' hC hs hw,hh,hpos,(split_norm hd hp').trans (hv w hw).2,
    fun i => (mul_div_cancel₀ _ hpos.ne').symm,?_,?_,?_⟩
  · unfold sqSum z
    simp only [div_pow, ← Finset.sum_div]
    change sqSum (offI H w) / r ^ 2 = 1
    have he : r ^ 2 = sqSum (offI H w) := Real.sq_sqrt (sqSum_nonneg _)
    rw [← he,div_self (by positivity)]
  · intro i hi
    simp [z,offI,hi]
  · intro i
    have hi : |offI H w i| ≤ cutoff d := by
      unfold offI
      split
      · rw [abs_zero,cutoff_eq]; positivity
      next h => exact le_of_not_gt fun hi => h (mem_head.mpr hi)
    unfold z
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    refine hi.trans ?_
    rw [cutoff_eq]
    field_simp
    linarith only [hr]

theorem eventually_log_gap (A : ℝ) (k q : ℕ) :
    ∀ᶠ d : ℕ in atTop, A * log d ^ k / √d ≤ 1 / log d ^ q := by
  have ht := (log_pow_div_sqrt (k+q)).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_ratio_large] with d hh hd
  have hp : 0 < log d := by linarith only [hd.2.1]
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_assoc,← pow_add,mul_div_assoc]
  exact hh.le

/-- The sparse decomposition holds for all normalized separators in the same sample. -/
theorem decomposition_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun d => (pilotLawMeasure d (n d)).real
        {v | ∃ w, Normalized v w ∧ ¬ Decomposed d C w}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hsp⟩ := spread_high_probability hn
  refine ⟨C,hC,?_⟩
  have hspr : Tendsto (fun d => (pilotLawMeasure d (n d)).real {v | ¬ Spread v C})
      atTop (𝓝 0) := by
    have hlim := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hsp
    rw [ENNReal.toReal_zero] at hlim
    exact hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hspr
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_size hn, eventually_ratio_large, eventually_log_gap (C+2*C^2) 10000 2200,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*(C+2*C^2))]
    with d hm hd hh hC'
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro v ⟨w,hw,hbad⟩ hv
  change Spread v C at hv
  have hp : 2 ≤ log d := hd.2.1
  have h1 : 1 ≤ log d := by linarith
  have h2 := hd.1
  have hs : 2*(C+2*C^2) ≤ log d ^ 2 := hC'.trans (le_self_pow₀ h1 (by decide))
  exact hbad (hv.decomposed hd.1 hp hC hs hh
    (by nlinarith only [hm,sq_nonneg (d:ℝ)]) hw)

end EllipsoidFitting.CriticalCLT.Separator
