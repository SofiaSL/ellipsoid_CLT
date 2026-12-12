import roadmap.ellipsoid_clt_last_block

/-!
# One-sided tests for unrestricted fits on a pilot deficit

A fit at a positive shifted level can be mixed with a capped witness at a
negative level. For a nearby fit the mixture gains Frobenius norm by positivity
of the PSD inner product. For a distant fit the penalty at the outer level
suffices. Reflecting the argument treats negative levels with a separate test.

Only the lower witness needs a cap. No trace localization of unrestricted
directions enters the passage from homogeneous scores to exclusion.
-/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace EllipsoidFitting.CriticalCLT

variable {d n : ℕ}

/-- Frobenius norm in the normalization where the trace-one identity has size one. -/
def sliceSize (X : Mat d) : ℝ := Real.sqrt ((d : ℝ) * frobInner X X)

theorem sliceSize_sq (X : Mat d) : sliceSize X ^ 2 = (d : ℝ) * frobInner X X :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (frobInner_self_nonneg X))

theorem one_le_sliceSize (X : Mat d) (ht : X.trace = 1) : 1 ≤ sliceSize X := by
  have h := frobInner_self_nonneg ((d : ℝ) • X - (1 : Mat d))
  rw [frobInner_sub_right, frobInner_comm, frobInner_sub_right,
    frobInner_comm (d := d) (_ - _) 1, frobInner_sub_right,
    frobInner_smul_left, frobInner_comm X, frobInner_smul_left,
    frobInner_smul_left, frobInner_one_right, frobInner_comm 1, frobInner_smul_left,
    frobInner_one_right, frobInner_one_one, ht] at h
  have hd : 0 < (d : ℝ) := by
    by_contra! hn
    have hz : d = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg d)
    subst d
    simp [Matrix.trace] at ht
  have hl : 1 ≤ (d : ℝ) * frobInner X X := by
    apply le_of_mul_le_mul_left _ hd
    linarith
  exact Real.one_le_sqrt.mpr hl

theorem sliceSize_sq_le_ten {X : Mat d} (hx : X.PosSemidef) (ht : X.trace = 1)
    (hc : ((10 : ℝ) • (1 : Mat d) - (d : ℝ) • X).PosSemidef) :
    sliceSize X ^ 2 ≤ 10 := by
  have h := frobInner_nonneg_of_posSemidef hx hc
  rw [frobInner_sub_right, frobInner_comm X, frobInner_smul_left,
    frobInner_one_left, ht, frobInner_comm X, frobInner_smul_left] at h
  rw [sliceSize_sq]
  linarith

/-- The cross term is nonnegative even when the two witnesses have different levels. -/
theorem sliceSize_mix_sq {X Y : Mat d} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * sliceSize X)^2 + (b * sliceSize Y)^2 ≤ sliceSize (a • X + b • Y)^2 := by
  have hr (A B : Mat d) (c : ℝ) : frobInner A (c • B) = c * frobInner A B := by
    rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
  rw [mul_pow, mul_pow, sliceSize_sq, sliceSize_sq, sliceSize_sq]
  simp only [frobInner_add_left, frobInner_add_right, frobInner_smul_left, hr,
    frobInner_comm Y X]
  have hc := frobInner_nonneg_of_posSemidef hx hy
  linarith only [show 0 ≤ (d : ℝ) * a * b * frobInner X Y by positivity]

private theorem score_mix (v : Fin n → Fin d → ℝ) (w : Fin n → ℝ)
    {x y a b : ℝ} {X Y : Mat d} (hx : InPilotSlice v x X) (hy : InPilotSlice v y Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    InPilotSlice v (a*x+b*y) (a • X + b • Y) ∧
    sliceScore v w (a*x+b*y) (a • X + b • Y) =
      a * sliceScore v w x X + b * sliceScore v w y Y := by
  have hl : 1 - (4 + (a*x+b*y)) / (d : ℝ) =
      a * (1 - (4+x) / (d : ℝ)) + b * (1 - (4+y) / (d : ℝ)) := by
    linear_combination (4 / (d : ℝ) - 1) * hab
  have hr (i : Fin n) : v i ⬝ᵥ ((a • X + b • Y) *ᵥ v i) =
      a * (v i ⬝ᵥ (X *ᵥ v i)) + b * (v i ⬝ᵥ (Y *ᵥ v i)) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨⟨(hx.1.smul ha).add (hy.1.smul hb), ?_, ?_⟩, ?_⟩
  · simp [Matrix.trace_add, Matrix.trace_smul, hx.2.1, hy.2.1, hab]
  · intro i hi
    rw [hr, hx.2.2 i hi, hy.2.2 i hi, hl]
  · unfold sliceScore
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hr, hl]; ring

/-- A single directional test at signed spacing s. Only the witness at −s
needs a size bound. The two upper bounds range over unrestricted slices.
The allowances correspond to a penalty c at s and 4c at 2s, with error c. -/
def DirectionalTest (v : Fin n → Fin d → ℝ) (s D c : ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (Y : Mat d), InPilotSlice v (-s) Y ∧
    sliceSize Y ^ 2 ≤ 10 ∧
    -(D + 2*c) * sliceSize Y ≤ sliceScore v w (-s) Y ∧
    (∀ X, InPilotSlice v 0 X → sliceScore v w 0 X ≤ -(D-c) * sliceSize X) ∧
    (∀ X, InPilotSlice v (2*s) X → sliceScore v w (2*s) X ≤ -(D+3*c) * sliceSize X)

private theorem size_gain {X Y : Mat d} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ht : X.trace = 1) (hY : sliceSize Y ^ 2 ≤ 10) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : b ≤ 2*a) :
    (101/100 : ℝ) * (b * sliceSize Y) ≤ sliceSize (a • X + b • Y) := by
  have h1 := one_le_sliceSize X ht
  have h2 : b^2 ≤ 4 * (a * sliceSize X)^2 := by
    have h : b ≤ 2 * (a * sliceSize X) := hle.trans (by nlinarith)
    nlinarith [sq_le_sq₀ hb (hb.trans h) |>.mpr h]
  have h3 := sliceSize_mix_sq hx hy ha hb
  have h4 := mul_le_mul_of_nonneg_left hY (sq_nonneg b)
  have h0 : 0 ≤ sliceSize (a • X + b • Y) := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ h0
  linarith only [h2, h3, h4, sq_nonneg b]

/-- A fit on the ray through s is impossible. Near the center mix to zero.
Beyond twice the spacing mix to 2s instead. -/
theorem DirectionalTest.excludes {v : Fin n → Fin d → ℝ} {s D c : ℝ}
    (h : DirectionalTest v s D c) (hc : 0 < c) (hD : 400*c ≤ D)
    {t : ℝ} (ht : 0 ≤ t) {X : Mat d} (hx : InPilotSlice v (t*s) X)
    (hz : ∀ w, sliceScore v w (t*s) X = 0) : False := by
  obtain ⟨w, Y, hy, hY, hlow, hmid, hout⟩ := h
  have hsy := one_le_sliceSize Y hy.2.1
  have mix {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
      (he : a*(t*s)+b*(-s) = x) :
      InPilotSlice v x (a • X + b • Y) ∧
        -(D + 2*c) * (b * sliceSize Y) ≤ sliceScore v w x (a • X + b • Y) := by
    obtain ⟨hi, hs⟩ := score_mix v w hx hy ha hb hab
    rw [he] at hi hs
    refine ⟨hi, ?_⟩
    rw [hs, hz]
    linarith only [mul_le_mul_of_nonneg_left hlow hb]
  have hp : 0 < 1+t := by linarith
  rcases le_or_gt t 2 with hnear | hfar
  · let a := 1 / (1+t)
    let b := t / (1+t)
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have hab : a + b = 1 := by unfold a b; field_simp
    obtain ⟨hi, hlo⟩ := mix ha hb hab (show a*(t*s)+b*(-s) = 0 by unfold a b; ring)
    have hgain := size_gain hx.1 hy.1 hx.2.1 hY ha hb
      (by unfold a b; rw [← mul_div_assoc]; gcongr; linarith)
    have hm := hlo.trans (hmid _ hi)
    have hd : 0 < D-c := by linarith
    by_cases hzero : b = 0
    · rw [show b * sliceSize Y = 0 by rw [hzero, zero_mul], mul_zero] at hm
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hd)
        (zero_lt_one.trans_le (one_le_sliceSize _ hi.2.1))).not_ge hm
    have hg := mul_le_mul_of_nonneg_left hgain hd.le
    have he := mul_pos (show 0 < (101/100 : ℝ) * (D-c) - (D+2*c) by linarith)
      (mul_pos (lt_of_le_of_ne hb (Ne.symm hzero)) (zero_lt_one.trans_le hsy))
    linarith only [hg, he, hm]
  · let a := 3 / (1+t)
    let b := (t-2) / (1+t)
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : 0 < b := div_pos (by linarith) hp
    have hab : a+b = 1 := by unfold a b; field_simp; ring
    obtain ⟨hi, hlo⟩ := mix ha hb.le hab
      (show a*(t*s)+b*(-s) = 2*s by unfold a b; field_simp; ring)
    have hsize : b * sliceSize Y ≤ sliceSize (a • X + b • Y) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans (sliceSize_mix_sq hx.1 hy.1 ha hb.le)
    have hm := hlo.trans (hout _ hi)
    have hg := mul_le_mul_of_nonneg_left hsize (show 0 ≤ D+3*c by linarith)
    linarith only [hm, hg, mul_pos hc (mul_pos hb (zero_lt_one.trans_le hsy))]


/-- Normalize an unrestricted fit once for every test direction. -/
private theorem fit_all_scores {v : Fin n → Fin d → ℝ} (hd : 0 < d) (hn : 0 < n)
    (hv : HasEllipsoidFit v) :
    ∃ x X, InPilotSlice v x X ∧ ∀ w, sliceScore v w x X = 0 := by
  obtain ⟨X, hX, hfit⟩ := hv
  have hx : X ≠ 0 := by
    intro he
    have h := hfit ⟨0, hn⟩
    simp [he] at h
  have ht : 0 < X.trace :=
    lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hx))
  let x := (d : ℝ) * (1 - X.trace⁻¹) - 4
  have hlevel : 1 - (4 + x) / (d : ℝ) = X.trace⁻¹ := by
    have hd' : (d : ℝ) ≠ 0 := by positivity
    unfold x
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hd', sub_sub_cancel]
  have he (i : Fin n) : v i ⬝ᵥ ((X.trace⁻¹ • X) *ᵥ v i) = 1 - (4 + x) / (d : ℝ) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hfit, mul_one, hlevel]
  refine ⟨x, X.trace⁻¹ • X, ⟨hX.smul (inv_nonneg.mpr ht.le), ?_, fun i _ => he i⟩, ?_⟩
  · simp [Matrix.trace_smul, ht.ne']
  · intro w
    simp [sliceScore, he]

/-- Different linear tests may be used on opposite sides of the central level.
There is no requirement that a single direction work on both sides. -/
theorem no_fit_of_directional_tests {v : Fin n → Fin d → ℝ} (hd : 0 < d) (hn : 0 < n)
    {h D c : ℝ} (hh : 0 < h) (hc : 0 < c) (hD : 400*c ≤ D)
    (hp : DirectionalTest v h D c) (hm : DirectionalTest v (-h) D c) :
    ¬ HasEllipsoidFit v := by
  intro hv
  obtain ⟨x, X, hx, hz⟩ := fit_all_scores hd hn hv
  rcases le_total 0 x with ha | ha
  · apply hp.excludes hc hD (div_nonneg ha hh.le) (X := X)
    · rwa [div_mul_cancel₀ _ hh.ne']
    · rwa [div_mul_cancel₀ _ hh.ne']
  · apply hm.excludes hc hD (div_nonneg (neg_nonneg.mpr ha) hh.le) (X := X)
    · rwa [mul_neg, div_mul_cancel₀ _ hh.ne', neg_neg]
    · rwa [mul_neg, div_mul_cancel₀ _ hh.ne', neg_neg]

/-- Only test clouds already on a deficit, using the fixed-level penalty from (S6).
The failure probability is an outer probability, so neither a test nor its
lower witness must be chosen measurably. -/
def DirectionalEstimate (m : ℕ → ℕ) : Prop :=
  ∀ s : ℝ, s ≠ 0 → |s| ≤ 1/2 →
    let c := kappa/4*s^2
    Tendsto (fun d => (pilotLawMeasure d (m d)).real
      {v | 400*c ≤ -pilotSurplusRV v ∧ ¬ DirectionalTest v s (-pilotSurplusRV v) c})
      atTop (𝓝 0)

/-- One-sided bounds for homogeneous scores suffice for unrestricted exclusion.
Paper: From three fixed levels to an unrestricted upper bound, (S1). -/
theorem pilotExclusion_of_directional {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α)
    (ht : DirectionalEstimate m) : PilotExclusion m := by
  intro ε hε
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 400 * (kappa/4 * h^2) < ε :=
    (show Continuous (fun h : ℝ => 400 * (kappa/4 * h^2)) by fun_prop).continuousAt.continuousWithinAt.tendsto
      |>.eventually_lt_const (by simpa using hε)
  obtain ⟨h, he, hh, h1⟩ := (small.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).exists
  have hh' : |h| ≤ 1/2 := by rwa [abs_of_pos hh]
  have hp := ht h hh.ne' hh'
  have hn := ht (-h) (neg_ne_zero.mpr hh.ne') (by rwa [abs_neg])
  dsimp only at hp hn
  rw [neg_sq] at hn
  have hlim := hp.add hn
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm.eventually_admissible] with d hd
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro v ⟨hv, hneg⟩
  have hD : 400 * (kappa/4 * h^2) ≤ -pilotSurplusRV v := by
    rw [← pilotSurplusRV_preimage_Ici hd.1] at hneg
    change ¬ -ε ≤ pilotSurplusRV v at hneg
    linarith
  by_cases hpos : DirectionalTest v h (-pilotSurplusRV v) (kappa/4*h^2)
  · exact Or.inr ⟨hD, fun hneg' =>
      no_fit_of_directional_tests hd.1 (hd.1.trans_le hd.2) hh
        (by have := kappa_pos; positivity) hD hpos hneg' hv⟩
  · exact Or.inl ⟨hD, hpos⟩

end EllipsoidFitting.CriticalCLT
