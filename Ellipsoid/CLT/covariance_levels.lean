import Ellipsoid.CLT.joint_coupling
import Ellipsoid.CLT.joint_transport
import Ellipsoid.CLT.loss_stop

/-! # Agreement of centered losses at two trace levels

On the same Gaussian rows, compare the first-block sums at a fixed level
in [3,5] and at level four. The coupled dimension process already removes
the deterministic bias. Subtracting the two summable drift errors leaves
the difference of the centered sums, with or without the width stops.
-/

noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace EllipsoidFitting.CriticalCLT.Level.Joint
open CenteredLoss
open PilotWidth (offset inBand Sample offset_update eventually_small_sample log_atTop)
open private PilotWidth.history_four from Ellipsoid.CLT.row_local

variable {d n : ℕ} {m : ℕ → ℕ} {a x : ℝ}

/-! ## Predictable centering on the original Gaussian sample -/

/-- Shifted dimension at level `a`, parametrized by the original rows.
Rescaling the history inside this function keeps the fresh row Gaussian. -/
def levelOffset (a : ℝ) (l : ℕ) (v : Sample d n) := offset l (history a v)

lemma levelOffset_four (hd : 4 < d) :
    levelOffset (d := d) (n := n) 4 = offset := by
  funext l v
  rw [levelOffset, PilotWidth.history_four hd]

lemma levelOffset_drift (hd : 4 < (d:ℝ)) (ha : a < d) (v : Sample d n) (i : Fin n) :
    CenteredLoss.drift (levelOffset a) i.val v = Mean a (cone a v i.val) := by
  unfold CenteredLoss.drift fresh
  rw [dite_eq_left i.isLt]
  unfold Mean
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only [levelOffset]
  rw [← level_increment hd ha, Shift.history_update, offset_update _ _ _ le_rfl]

private def driftError (a : ℝ) (j : ℕ) (v : Sample d n) :=
  (∑ l ∈ Finset.range j, (CenteredLoss.drift (levelOffset a) l v - bias a d)) / d

private lemma driftError_bound (a : ℝ) (hm : CriticalScale m x) :
    ∀ᶠ d in atTop, ∀ v : Sample d (m d), Routine a v →
      |driftError a (pilotCount d (m d)) v| ≤ 1300 / log d := by
  have hc := capControl a
  unfold CapControl at hc
  filter_upwards [hc, large, PilotWidth.Shift.terminal_range hm, eventually_small_sample hm,
    log_atTop.eventually_ge_atTop (10^20),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop a)]
    with d hcap hd hr hsmall hL ha
  intro v hv
  let j := pilotCount d (m d)
  have hj : j ≤ m d := Nat.sub_le _ _
  have hj' : (j : ℝ) ≤ m d := by exact_mod_cast hj
  have hsum := rate_sum hd (hj'.trans hsmall.1)
    ((Real.log_le_log (by positivity) (add_le_add_left hj' 1)).trans hsmall.2)
  have h4 : 4 < (d : ℝ) := by exact_mod_cast hd.dim
  have hp := hd.pos
  have hn := hd.hd
  have h : (∑ l ∈ Finset.range j, |CenteredLoss.drift (levelOffset a) l v - bias a d|)
      ≤ ∑ l ∈ Finset.range j, 100 * rate d j l := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hi := Finset.mem_range.mp hl
    rw [levelOffset_drift h4 ha v ⟨l, hi.trans_le hj⟩]
    exact hcap v ⟨hd, hL, hr.1, hi⟩ (hv l hi)
  rw [← Finset.mul_sum] at h
  rw [driftError, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (h.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))) (Nat.cast_nonneg d)).trans_eq ?_
  field_simp
  ring

private lemma centered_identity (a : ℝ) (j : ℕ) (v : Sample d n)
    (A : ℕ → Set (Sample d n)) (ha : ∀ l < j, v ∈ A l) :
    total (stoppedX (levelOffset a) A) j v =
      (levelOffset a j v - levelOffset a 0 v - j * bias a d) / d - driftError a j v := by
  have h : total (stoppedX (levelOffset a) A) j v =
      ∑ l ∈ Finset.range j, (levelOffset a (l+1) v - levelOffset a l v -
        CenteredLoss.drift (levelOffset a) l v) / d :=
    Finset.sum_congr rfl fun l hl => indicator_of_mem (ha l (Finset.mem_range.mp hl)) _
  rw [h, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun l => levelOffset a l v) j, driftError,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Telescoping the two centered sums leaves the coupled process and the
two errors in replacing predictable drift by deterministic bias.
Paper: Companion Proposition 8.3, two systems. -/
private lemma centered_difference (a : ℝ) (j : ℕ) (v : Sample d n)
    (A B : ℕ → Set (Sample d n)) (ha : ∀ l < j, v ∈ A l) (hb : ∀ l < j, v ∈ B l) :
    total (stoppedX (levelOffset a) A) j v - total (stoppedX (levelOffset 4) B) j v =
      changeAt a j v / d - driftError a j v + driftError 4 j v := by
  have h0 : levelOffset a 0 v = levelOffset 4 0 v := by
    simpa [changeAt, levelOffset, sub_eq_zero] using change_zero a v
  rw [centered_identity a j v A ha, centered_identity 4 j v B hb, h0]
  unfold levelOffset changeAt
  ring

/-! ## Agreement through the last pilot row -/

/-- The two systems can use different stopping rules as long as both
reach the reserve on regular paths. All probabilities use the original
joint sample of rows.
Paper: Companion Proposition 8.3, two fixed levels. -/
theorem centered_loss_agreement_of_routine (hm : CriticalScale m x) (ha : a ∈ Icc (3:ℝ) 5)
    (A B : ∀ d, ℕ → Set (Sample d (m d)))
    (hs : ∀ᶠ d in atTop, ∀ v : Sample d (m d), Routine a v → Routine 4 v →
      ∀ l < pilotCount d (m d), v ∈ A d l ∧ v ∈ B d l)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v |
      ε ≤ |total (stoppedX (levelOffset a) (A d)) (pilotCount d (m d)) v -
        total (stoppedX offset (B d)) (pilotCount d (m d)) v|}) atTop (𝓝 0) := by
  let η := min (ε / 4) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη' : η + η + η < ε := by linarith only [hε, show η ≤ ε / 4 from min_le_left _ _]
  have hl : Tendsto (fun d : ℕ => 1300 / log d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_atTop
  have ha' := Shift.bandEstimate a hm
  have h4 := Shift.bandEstimate 4 hm
  have ht := transport hm ha (coupling ha) ha' h4 η hη (min_le_right _ _)
  have h := (routine hm ha').add ((routine hm h4).add ht)
  simp only [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hs, driftError_bound a hm, driftError_bound 4 hm,
    hl.eventually_le_const hη, eventually_gt_atTop (4 : ℕ)] with d hs da d4 he hd
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    (measureReal_union_le _ _)))
  refine measureReal_mono ?_
  intro v hv
  by_cases hva : Routine a v
  case neg => exact .inl hva
  by_cases hv4 : Routine 4 v
  case neg => exact .inr (.inl hv4)
  right
  right
  let j := pilotCount d (m d)
  by_contra hbad
  have hp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hc : |changeAt a j v / d| ≤ η := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact le_of_not_gt hbad
  have hs' := hs v hva hv4
  change ε ≤ |total (stoppedX (levelOffset a) (A d)) j v -
    total (stoppedX offset (B d)) j v| at hv
  rw [← levelOffset_four hd, centered_difference a j v (A d) (B d)
    (fun l h => (hs' l h).1) (fun l h => (hs' l h).2)] at hv
  exact hv.not_gt (((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hc ((da v hva).trans he))) ((d4 v hv4).trans he))).trans_lt hη')

/-- The normalized centered sums at levels `a` and four agree in probability.
Paper: Companion Proposition 8.3, two fixed levels. -/
theorem centered_loss_agreement (hm : CriticalScale m x) (ha : a ∈ Icc (3:ℝ) 5)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v |
      ε ≤ |total (stoppedX (levelOffset a) (fun _ => univ)) (pilotCount d (m d)) v -
        total (stoppedX offset (fun _ => univ)) (pilotCount d (m d)) v|}) atTop (𝓝 0) :=
  centered_loss_agreement_of_routine hm ha (fun _ _ => univ) (fun _ _ => univ)
    (.of_forall fun _ _ _ _ _ _ => ⟨mem_univ _, mem_univ _⟩) ε hε

private lemma routine_inBand {v : Sample d n} (h : Routine a v) {l : ℕ}
    (hl : l < pilotCount d n) : history a v ∈ inBand l :=
  (PilotWidth.alive _ _ _ _ _).mpr ⟨hl, fun i hi => (h i (hi.trans_lt hl)).banded⟩

/-- Agreement persists when each system stops at its own first exit
from the width band.
Paper: Companion Proposition 8.3, two fixed levels. -/
theorem centered_loss_agreement_stopped (hm : CriticalScale m x) (ha : a ∈ Icc (3:ℝ) 5)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun d => (pilotLawMeasure d (m d)).real {v |
      ε ≤ |total (stoppedX (levelOffset a) (fun l => history a ⁻¹' inBand l))
          (pilotCount d (m d)) v -
        total (stoppedX offset inBand) (pilotCount d (m d)) v|}) atTop (𝓝 0) := by
  refine centered_loss_agreement_of_routine hm ha (fun _ l => history a ⁻¹' inBand l)
    (fun _ => inBand) ?_ ε hε
  filter_upwards [eventually_gt_atTop (4 : ℕ)] with d hd
  intro v h₁ h₂ l hl
  constructor
  · rw [mem_preimage]
    exact routine_inBand h₁ hl
  simpa only [PilotWidth.history_four hd] using routine_inBand h₂ hl

end EllipsoidFitting.CriticalCLT.Level.Joint
