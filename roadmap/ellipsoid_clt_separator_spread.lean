import roadmap.ellipsoid_clt_separator_radial

/-!
# Uniform spread of full-sample separators

At the threshold √d / (d² log⁴ d) the head has total absolute mass O(log⁴ d / √d),
and the remaining coordinates have Euclidean norm O(1/d). Both estimates hold with
high probability simultaneously for every normalized strict separator. They use
separate tests in the dual inequality so the logarithmic loss only affects the head.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Matrix
open scoped Topology ENNReal
namespace EllipsoidFitting.CriticalCLT.Separator
open TighterWindow

variable {d m : ℕ}

/-- A single deterministic choice of the exceptional coordinates. -/
def exceptional (d : ℕ) (w : Fin m → ℝ) :=
  Finset.univ.filter (fun i => strength d / (d:ℝ)^2 < |w i|)

theorem off_exceptional (d : ℕ) (w : Fin m → ℝ) (i : Fin m) :
    |offI (exceptional d w) w i| ≤ strength d / (d:ℝ)^2 := by
  unfold offI
  split
  · rw [abs_zero]
    unfold strength
    positivity
  next h => simpa [exceptional] using h

private lemma sign_test (w : Fin m → ℝ) (T : Finset (Fin m)) :
    ∃ z : Fin m → ℝ, (∀ i, |z i| ≤ 1) ∧ l2 z = √T.card ∧
      ∑ i, w i * z i = l1 (onI T w) := by
  let z (i : Fin m) := if i ∈ T then (if 0 ≤ w i then (1:ℝ) else -1) else 0
  refine ⟨z, fun i => ?_, ?_, ?_⟩
  · unfold z; split_ifs <;> norm_num
  · have he (i : Fin m) : z i ^ 2 = if i ∈ T then 1 else 0 := by
      unfold z; split_ifs <;> norm_num
    simp [l2, sqSum, he]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold z onI
    split_ifs <;> simp_all [abs_of_nonneg, abs_of_neg]

/-- Any head, including one chosen after observing all the rows, satisfies this
deterministic mass bound. -/
theorem PairingBound.head {v : Fin m → Fin d → ℝ} {C : ℝ} (hv : PairingBound v C)
    {w : Fin m → ℝ} (hw : Normalized v w) (T : Finset (Fin m)) :
    l1 (onI T w) ≤ C * (1 / strength d + √T.card / d) := by
  obtain ⟨z,hz,hl,he⟩ := sign_test w T
  rw [← he, ← hl]
  exact hv w hw z 1 zero_le_one hz

private lemma head_scalar {a D M C H : ℝ} (ha : 0 < a) (hD : 0 < D) (hH : 0 ≤ H)
    (hm : M ≤ C * (1/a + √H / D)) (hh : H * (a / D^2) ≤ M) :
    M ≤ (2*C + C^2) / a := by
  have h1 : (a * (√H / D))^2 ≤ a * M := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh ha.le)
    rw [mul_pow, div_pow, sq_sqrt hH]
    ring
  have h2 := mul_le_mul_of_nonneg_left hm ha.le
  rw [show a * (C * (1/a + √H / D)) = C + C * (a * (√H / D)) by field_simp] at h2
  rw [le_div_iff₀ ha]
  nlinarith only [h1,h2,sq_nonneg (a * (√H / D) - C)]

theorem PairingBound.exceptional_mass {v : Fin m → Fin d → ℝ} {C : ℝ}
    (hv : PairingBound v C) (hd : 0 < d) (ha : 0 < strength d)
    {w : Fin m → ℝ} (hw : Normalized v w) :
    l1 (onI (exceptional d w) w) ≤ (2*C + C^2) / strength d := by
  let T := exceptional d w
  refine head_scalar ha (by positivity) (by positivity) (hv.head hw T) ?_
  have he : l1 (onI T w) = ∑ i ∈ T, |w i| := by
    simp [l1, onI, Finset.sum_filter, apply_ite abs, T, exceptional]
  rw [he, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2.le)

private lemma tail_scalar {a D L C : ℝ} (ha : 0 < a) (hD : 0 < D) (hC : 0 < C)
    (hl : L^2 ≤ C * ((a / D^2)/a + L/D)) : L ≤ (2*C + 1) / D := by
  rw [show a / D^2 / a = 1 / D^2 by field_simp] at hl
  have he : (D*L)^2 ≤ C * (1 + D*L) := by
    refine (le_of_eq (by ring : (D*L)^2 = D^2 * L^2)).trans
      ((mul_le_mul_of_nonneg_left hl (sq_nonneg D)).trans_eq ?_)
    field_simp
  rw [le_div_iff₀ hD]
  by_contra! h
  have hb : 0 < 1 + D * L := by linarith
  nlinarith only [he, mul_lt_mul_of_pos_right h hb, hC, sq_nonneg (D*L)]

theorem PairingBound.bulk_norm {v : Fin m → Fin d → ℝ} {C : ℝ}
    (hv : PairingBound v C) (hd : 0 < d) (ha : 0 < strength d) (hC : 0 < C)
    {w : Fin m → ℝ} (hw : Normalized v w) :
    l2 (offI (exceptional d w) w) ≤ (2*C+1)/d := by
  let t := offI (exceptional d w) w
  refine tail_scalar ha (by positivity) hC (le_trans (le_of_eq ?_)
    (hv w hw t _ (by positivity) (off_exceptional _ _)))
  rw [l2, Real.sq_sqrt (sqSum_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold t offI
  split <;> simp [sq]

def Spread (v : Fin m → Fin d → ℝ) (C : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, Normalized v w →
    l1 (onI (exceptional d w) w) ≤ C / strength d ∧
    l2 (offI (exceptional d w) w) ≤ C/d

theorem spread_high_probability {n : ℕ → ℕ} {α : ℝ} (hn : CriticalScale n α) :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun d => stdGaussianSample d (n d) {v | ¬ Spread v C}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hlim⟩ := pairingBound_high_probability hn
  refine ⟨2*C+C^2+1, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with d hd
  have hp : 0 < d := by omega
  have hl : 0 < log d := Real.log_pos (by exact_mod_cast hd)
  have ha : 0 < strength d := by unfold strength; positivity
  apply measure_mono
  intro v hv h
  change PairingBound v C at h
  apply hv
  intro w hw
  exact ⟨(h.exceptional_mass hp ha hw).trans (div_le_div_of_nonneg_right (by linarith) ha.le),
    (h.bulk_norm hp ha hC hw).trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))⟩

end EllipsoidFitting.CriticalCLT.Separator
