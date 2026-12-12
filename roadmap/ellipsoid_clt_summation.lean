import roadmap.ellipsoid_clt_adaptive
import roadmap.ellipsoid_clt_row_tail

/-!
# Summing the rank-one row errors

The first rows allow a logarithmic loss. Near the endpoint both the
inverse squared relative width and the cubic Taylor remainder grow.
The last block cutoff and the harmonic sum control both simultaneously.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.PilotWidth
open RowVariation

variable {m : ℕ → ℕ} {α : ℝ}

/-- The truncated row moment and the probability that truncation matters.
Paper: Successive sections, Section 4, equation (7). -/
def TruncatedEstimate (n : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in atTop, ∀ l < pilotCount d (n d), ∀ v : Fin (n d) → Fin d → ℝ,
    |offset l v| ≤ band d →
    let K := prefixCone v l
    let T := log d / (√K.dimension / d)
    |1 - 2 * ∫ g, loss K T g ∂standardPointLaw d| ≤ bias C d (n d) l ∧
    escapeProbability K T ≤ 1 / (d:ℝ)^8

theorem TruncatedEstimate.moments (hw : TruncatedEstimate m) (hm : CriticalScale m α) :
    LocalMoments m := by
  obtain ⟨_,hC,he⟩ := hw
  exact localMoments_of_truncation hm hC he

/-- Slightly enlarge the early range to avoid rounding its boundary. -/
def earlyCount (d : ℕ) : ℕ := ⌊(d:ℝ)^2 / log d ^ 100⌋₊

def allowance (d l : ℕ) (δ ε : ℝ) :=
  (if l < earlyCount d then log d ^ 16 / (d:ℝ)^2 else 0) +
  ε / (d:ℝ)^2 + 1 / (log d ^ 15 * δ) + log d ^ 61 / d * (√((d:ℝ)/δ))^3

/-- The three ranges of the row comparison with one extra log factor
available for constants. No simultaneous estimates over all data are needed.
Paper: Successive sections, Section 6, equations (15)–(17). -/
def LocalComparison (m : ℕ → ℕ) : Prop :=
  ∀ u ε : ℝ, 0 < ε → Tendsto (fun d => (pilotLawMeasure d (m d)).real
    {v | ∃ l < pilotCount d (m d), |offset l v| ≤ band d ∧
      allowance d l (prefixCone v l).dimension ε < ‖comparisonError (prefixCone v l) u‖})
        atTop (𝓝 0)

private lemma width_aux {D M H L δ p : ℝ} (hd : 0 < D) (hp : 4 ≤ p)
    (hh : M-H ≤ D*p^70) (hv : -(D*p^70) ≤ δ-(H-L)) (hr : D*p^127 ≤ M-L) :
    (M-L)/2 ≤ δ ∧ D*p^126 ≤ δ := by
  have hp' : 1 ≤ p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' (by decide : 70 ≤ 126)) hd.le
  have h₂ : 4*(D*p^126) ≤ D*p^127 := by
    rw [pow_succ p 126, ← mul_assoc D, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg hd.le (pow_nonneg (by linarith) _))
  have h₃ : 0 ≤ D*p^126 := mul_nonneg hd.le (pow_nonneg (by linarith) _)
  constructor <;> linarith only [h₁,h₂,h₃,hh,hv,hr]

private theorem cutoff_aux (D p : ℝ) (n r : ℕ) (hn : 127 ≤ n) (hd : 0 ≤ D) (hp : 1 ≤ p)
    (h : ⌊D*p^n⌋₊ < r) : D*p^127 ≤ (r:ℝ) := by
  have ht : (⌊D*p^n⌋₊:ℝ) + 1 ≤ (r:ℝ) := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hn) hd).trans
    ((Nat.lt_floor_add_one _).le.trans ht)

set_option maxRecDepth 4096 in
theorem width_lower (hm : CriticalScale m α) :
    ∀ᶠ d in atTop, ∀ l < pilotCount d (m d), ∀ v : Fin (m d) → Fin d → ℝ,
      |offset l v| ≤ band d →
      ((m d - l : ℕ):ℝ)/2 ≤ (prefixCone v l).dimension ∧
      (d:ℝ)*log d ^ 126 ≤ (prefixCone v l).dimension := by
  filter_upwards [log_atTop.eventually_ge_atTop 4, eventually_gt_atTop (0:ℕ),
    hm.haar_slack.eventually_const_lt (show α+kappa-1 < α+kappa by linarith),
    ((tendsto_pow_atTop (by decide : (70:ℕ) ≠ 0)).comp log_atTop).eventually_ge_atTop
      (1-(α+kappa))] with d hp hd hα hband
  have hd' : (0:ℝ) < d := by positivity
  have hh := (lt_div_iff₀ hd').mp hα
  change 1-(α+kappa) ≤ log d^70 at hband
  have hbound : (m d:ℝ) - haarCenter d ≤ (d:ℝ)*log d^70 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hband hd'.le]
  intro l hl v hv
  unfold pilotCount at hl
  have hr : lastBlockSize d < m d - l := by omega
  rw [Nat.cast_sub (by omega : l ≤ m d)]
  apply width_aux hd' hp hbound (abs_le.mp hv).1
  rw [← Nat.cast_sub (by omega : l ≤ m d)]
  exact cutoff_aux d (log d) 1000 _ (by decide) hd'.le (by linarith) hr

private lemma singular_bound {p D δ r : ℝ} (hd : 0 < D) (hp : 1 ≤ p) (hr : 0 < r)
    (hδ : r/2 ≤ δ) (hlarge : D*p^126 ≤ δ) :
    1/(p^15*δ) + p^61/D * (√(D/δ))^3 ≤ (4/p^2)*(1/r) := by
  have hp' : 0 < p := by linarith
  have hδ' : 0 < δ := by linarith
  have hs : √(D/δ) ≤ 1/p^63 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ hδ' (by positivity), one_mul]
    exact hlarge
  have h₁ : 1/(p^15*δ) ≤ 1/(p^2*δ) := by
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by decide : 2 ≤ 15)) hδ'.le)
  have h₂ : p^61/D * (√(D/δ))^3 ≤ 1/(p^2*δ) := by
    rw [pow_succ _ 2, sq_sqrt (by positivity)]
    calc
      _ ≤ p^61 / D * (D/δ * (1/p^63)) := by gcongr
      _ = _ := by field_simp
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul]
  field_simp
  linarith

private lemma early_sum {d : ℕ} (hd : 0 < d) (hp : 1 ≤ log d) (j : ℕ) :
    (∑ l ∈ Finset.range j, if l < earlyCount d then log d ^ 16 / (d:ℝ)^2 else 0)
      ≤ 1 / log d := by
  have hp' : 0 < log d := by linarith
  rw [← Finset.sum_filter]
  have hs : (Finset.range j).filter (fun l => l < earlyCount d) ⊆
      Finset.range (earlyCount d) :=
    fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (earlyCount d:ℝ) ≤ (d:ℝ)^2/log d^17 := calc
    _ ≤ (d:ℝ)^2/log d^100 := Nat.floor_le (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hp (by decide))
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ log d^16 / (d:ℝ)^2)).trans
    (by field_simp; exact le_rfl)

private lemma allowance_sum {d n : ℕ} (hd : 0 < d) (hp : 1 ≤ log d)
    (hn : (n:ℝ) ≤ (d:ℝ)^2) (hlog : log ((n:ℝ)+1) ≤ 3*log d)
    {ε : ℝ} (hε : 0 < ε) (δ : ℕ → ℝ)
    (hδ : ∀ l < pilotCount d n, ((n-l:ℕ):ℝ)/2 ≤ δ l ∧ (d:ℝ)*log d ^ 126 ≤ δ l) :
    ∑ l ∈ Finset.range (pilotCount d n), allowance d l (δ l) ε ≤ 25 / log d + ε := by
  let j := pilotCount d n
  have hj : j ≤ n := Nat.sub_le _ _
  have hp' : 0 < log d := by linarith
  have h₁ : ∑ l ∈ Finset.range j, ε/(d:ℝ)^2 ≤ ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm (j:ℝ)]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans hn) hε.le
  have h₂ : ∑ l ∈ Finset.range j, (1/(log d ^ 15 * δ l) +
      log d ^ 61 / d * (√((d:ℝ)/δ l))^3) ≤ 24/log d := by
    apply le_trans (b := ∑ l ∈ Finset.range j, (4/log d^2)*(1/((n-l:ℕ):ℝ)))
    · apply Finset.sum_le_sum
      intro l hl
      have h := hδ l (Finset.mem_range.mp hl)
      have hl' : l < n := (Finset.mem_range.mp hl).trans_le hj
      exact singular_bound (by positivity) hp (by exact_mod_cast Nat.sub_pos_of_lt hl') h.1 h.2
    rw [← Finset.mul_sum]
    have h := (remaining_sum j _ hj).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/log d^2)).trans
    field_simp
    norm_num
  unfold allowance
  simp_rw [add_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  apply (add_le_add (early_sum hd hp j) (add_le_add h₁ h₂)).trans
  exact le_of_eq (by ring)

/-- The three-range bounds are summable in probability.
Paper: Successive sections, Section 6, equation (17). -/
theorem cumulative (hm : CriticalScale m α) (hw : LocalMoments m) (hc : LocalComparison m) :
    CumulativeComparison m := by
  intro u ε hε
  have h := (width_control hm hw).add (hc u _ (half_pos hε))
  rw [zero_add] at h
  have ht : Tendsto (fun d : ℕ => 25/log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [width_lower hm, eventually_small_sample hm, log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ), ht.eventually_lt_const (half_pos hε)] with d hl hs hp hd ht'
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro v hv
  by_cases he : stop offset (pilotCount d (m d)) (band d) v < pilotCount d (m d)
  · exact Or.inl he
  right
  have hb (l : ℕ) (hj : l < pilotCount d (m d)) : |offset l v| ≤ band d :=
    ((alive offset _ _ v l).mp (hj.trans_le (not_lt.mp he))).2 l le_rfl
  by_contra hbad
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hbad
  have hsum := allowance_sum hd hp hs.1 hs.2 (half_pos hε)
    (fun l => (prefixCone v l).dimension) (fun l hj => hl l hj v (hb l hj))
  simp only [mem_ofPred_eq] at hv
  apply (not_le_of_gt hv)
  refine le_trans (Finset.sum_le_sum ?_) (hsum.trans (by linarith only [ht']))
  intro l h
  exact hbad l (Finset.mem_range.mp h) (hb l (Finset.mem_range.mp h))

theorem pilotStep_of_truncation (hm : CriticalScale m α)
    (hw : TruncatedEstimate m) (hc : LocalComparison m) : PilotStepEstimate m :=
  pilotStep_of_local hm (hw.moments hm) (cumulative hm (hw.moments hm) hc)

end EllipsoidFitting.CriticalCLT.PilotWidth
