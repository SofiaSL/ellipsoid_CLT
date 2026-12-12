import roadmap.ellipsoid_clt_offset_loss
import roadmap.ellipsoid_clt_pilot_tails

/-!
# Gaussian pilot loss on the logarithmic scales

At the critical pilot sample size, every deterministic family of atypical
PSD remainders has large expected optimal Gaussian loss conditional on
sufficient offset energy. The latter condition fails with exponentially
small probability for offsets produced by a fixed discarded matrix.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology RealInnerProductSpace
namespace EllipsoidFitting.CriticalCLT.Offset
open TighterWindow

variable {d j : ℕ} {m : ℕ → ℕ} {α : ℝ}

def ζ (d : ℕ) := (log (d:ℝ)^8000)⁻¹
def η (d : ℕ) := (log (d:ℝ)^20000)⁻¹
def ε (d : ℕ) := ((d:ℝ)^3)⁻¹

/-! ## Comparing the logarithmic scales -/

private lemma log_eventually (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, log (d:ℝ)^k ≤ (d:ℝ) := by
  have h : Tendsto (fun d : ℕ => log (d:ℝ)^k / (d:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (k:ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with d hd hh
  simpa using ((div_lt_iff₀ (by positivity : (0:ℝ) < d)).mp hh).le

private lemma large_log (x : ℝ) : ∀ᶠ d : ℕ in atTop, x ≤ log (d:ℝ) :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop x)

private lemma separated (hL : 8388608 ≤ log (d:ℝ)) :
    0 ≤ η d ∧ 17*η d ≤ 1/8 ∧ 2048*(17*η d) ≤ (ζ d)^2 := by
  let L := log (d:ℝ)
  have h : 1 ≤ L := by unfold L; linarith
  have hp : 0 < L := by linarith
  change 0 ≤ (L^20000)⁻¹ ∧ 17*(L^20000)⁻¹ ≤ 1/8 ∧
    2048*(17*(L^20000)⁻¹) ≤ ((L^8000)⁻¹)^2
  refine ⟨by positivity,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hu := le_self_pow₀ h (by decide : (20000:ℕ) ≠ 0)
    change 8388608 ≤ L at hL
    linarith
  field_simp
  change 8388608 ≤ L at hL
  exact le_trans (by linarith : (2048:ℝ)*17 ≤ L)
    (le_self_pow₀ h (by decide : (4000:ℕ) ≠ 0))

private lemma entropy (hL : 8388608 ≤ log (d:ℝ)) (hj : 0 < j) (hhi : (j:ℝ) ≤ (d:ℝ)^2) :
    4194304 * (η d ^ 6 * log j) ≤ ζ d ^ 4 := by
  have h : 1 ≤ log (d:ℝ) := by linarith
  have hp : 0 < log (d:ℝ) := by linarith
  have hj' := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow] at hj'
  norm_num at hj'
  rw [η,ζ]
  rw [inv_pow,inv_pow,← pow_mul,← pow_mul]
  field_simp
  have hu : 4194304 * log j ≤ log (d:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hL hp.le]
  refine le_trans (b := log (d:ℝ)^2 * log (d:ℝ)^(8000*4:ℕ)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ log (d:ℝ)^(8000*4:ℕ))]
  rw [← pow_add]
  exact pow_le_pow_right₀ h (by decide)

private lemma gaussian_tail (hd : 33554432 ≤ d) (hL : 1 ≤ log (d:ℝ))
    (hp : log (d:ℝ)^32000 ≤ (d:ℝ)) :
    4 * exp (-((d:ℝ)^2 * (ζ d)^4)/4194304) ≤ 1/2 := by
  have hd' : (33554432:ℝ) ≤ d := by exact_mod_cast hd
  have hu : (d:ℝ) ≤ (d:ℝ)^2 * (ζ d)^4 := by
    unfold ζ
    rw [inv_pow,← pow_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity),sq]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp ((d:ℝ)^2 * (ζ d)^4/4194304)]


/-! ## Pilot sample size -/

private lemma pilot_lower (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, (d:ℝ)^2/4 * (1-17*η d) ≤ pilotCount d (m d) := by
  filter_upwards [hm.eventually_lastBlockSize_le,log_eventually 21000,large_log 1,
    large_log (α+kappa+1),eventually_gt_atTop (0:ℕ),
    hm.haar_slack.eventually (gt_mem_nhds (show α + kappa < α+kappa+1 by linarith))]
    with d hlast hp hL ha hd hm'
  have hpos : (0:ℝ) < d := by positivity
  have hlog : 0 < log (d:ℝ) := by linarith
  have hh : haarCenter d - (m d:ℝ) ≤ log (d:ℝ)^1000 * d := by
    apply (div_le_iff₀ hpos).mp
    exact hm'.le.trans (ha.trans (le_self_pow₀ hL (by decide : (1000:ℕ) ≠ 0)))
  have hu : (lastBlockSize d:ℝ) ≤ (d:ℝ) * log (d:ℝ)^1000 :=
    Nat.floor_le (by positivity)
  have hv : log (d:ℝ)^1000 ≤ (d:ℝ) * η d := by
    rw [η]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_add]
    exact hp
  rw [pilotCount,Nat.cast_sub hlast]
  unfold haarCenter at hh
  linarith only [hpos,hh,hu,mul_le_mul_of_nonneg_right hv hpos.le,
    show 0 ≤ (d:ℝ)^2*η d by unfold η; positivity]

private lemma pilot_sizes (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, 0 < pilotCount d (m d) ∧ (pilotCount d (m d):ℝ) ≤ (d:ℝ)^2 ∧
      (d:ℝ)^2/4 * (1-17*η d) ≤ pilotCount d (m d) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),pilot_lower hm,
    hm.pilotCount_div_sq.eventually (Ioo_mem_nhds
      (by norm_num : (0:ℝ) < 1/4) (by norm_num : (1:ℝ)/4 < 1))] with d hd hlo hh
  have hp : (0:ℝ) < (d:ℝ)^2 := by positivity
  have hu := ((lt_div_iff₀ hp).mp hh.1)
  have hv := ((div_lt_iff₀ hp).mp hh.2)
  rw [zero_mul] at hu
  rw [one_mul] at hv
  exact ⟨by exact_mod_cast hu,hv.le,hlo⟩


/-! ## The Gaussian pilot estimate -/

/-- The trial set may have additional constraints, including an operator
norm cap and an orthogonality constraint. Only the following three
properties are needed for its Gaussian lower bound. -/
def atypical (T B : MatE d) : Prop :=
  (toMat B).PosSemidef ∧ |‖T‖^2 + ‖B‖^2 - 1| ≤ ε d ∧
    ζ d / 2 ≤ |directionTrace (T+B) - traceCenter d|

/-- Uniform conditional Gaussian bounded-loss estimate at the critical
pilot size. The estimate holds for every deterministic offset vector
satisfying the deletion bound.
Paper: From three fixed levels to an unrestricted upper bound, (S3)–(S5). -/
theorem pilot_gaussian (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      ∀ (T : MatE d) (z : Fin j → ℝ), adequate z (η d) ‖T‖ →
      ∀ (S : Set (MatE d)), S.Nonempty → (∀ B ∈ S, atypical T B) →
        (Measure.pi fun _ : Fin j => stdGaussian (MatE d)).real
            (lowLoss S z (j*η d^6)) ≤ 4 * exp (-((d:ℝ)^2 * (ζ d)^4)/4194304) ∧
        η d^6/4 ≤ ∫ Γ, bestLoss S z Γ / (j:ℝ) ∂(Measure.pi fun _ => stdGaussian (MatE d)) := by
  filter_upwards [pilot_sizes hm,large_log 8388608,log_eventually 32000,
    log_eventually 20000,log_trace_width_gap 8000,eventually_ge_atTop (33554432:ℕ)]
    with d hs hL hp hp' hw hd
  obtain ⟨hj,hhi,hlo⟩ := hs
  have hsep := separated hL
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hlog : 0 < log (d:ℝ) := by linarith
  have he : ε d ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hd')
  have he' : ε d ≤ η d := by
    rw [ε,η]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity : 0 < log (d:ℝ)^20000)
      (hp'.trans (le_self_pow₀ hd' (by decide : (3:ℕ) ≠ 0)))
  intro j T z hz S hS h
  have hwidth := hw S hS (by
    intro B hB
    obtain ⟨hb,heB,ht⟩ := h B hB
    exact ⟨hb,T,by unfold ε at heB; linarith [(abs_le.mp heB).2],ht⟩)
  have H := adequate_loss_tail (d := d) (j := j) (ζ := ζ d) (η := η d) (ε := ε d) hsep.1 hsep.2.1 he hsep.2.2 hj hlo hhi (entropy hL hj hhi)
    z hz hS hwidth (by
      intro B hB
      obtain ⟨_,heB,_⟩ := h B hB
      obtain ⟨hl,hu⟩ := abs_le.mp heB
      constructor <;> linarith only [hl,hu,he',hsep.1])
  exact ⟨H,bestLoss_mean hS hj (H.trans (gaussian_tail hd (by linarith) hp))⟩

/-- A single exceptional set controls all trial families for the fixed
discarded matrix, independent of the operator norm cap.
Paper: From three fixed levels to an unrestricted upper bound, (S3)–(S5). -/
theorem pilot_rankOne_offsets (hm : CriticalScale m α) :
    ∀ᶠ d : ℕ in atTop, let j := pilotCount d (m d)
      ∀ T : Mat d, T.IsHermitian → ‖ofMat T‖ ≤ 1 →
        (pilotLawMeasure d j).real
          {v | ∃ S : Set (MatE d), S.Nonempty ∧ (∀ B ∈ S, atypical (ofMat T) B) ∧
            (∫ Γ, bestLoss S (offsets T v) Γ / (j:ℝ)
              ∂(Measure.pi fun _ => stdGaussian (MatE d))) < η d^6/4} ≤
              exp (-(j:ℝ)*η d^2) := by
  filter_upwards [pilot_gaussian hm,large_log 8388608] with d hg hL
  dsimp only at hg ⊢
  generalize pilotCount d (m d) = j at hg ⊢
  have hpos := (separated hL).1
  generalize η d = x at hg hpos ⊢
  generalize ζ d = y at hg
  intro T hT ht
  refine (measureReal_mono ?_).trans (inadequate_tail j (d := d) (η := x) hpos hT ht)
  intro v hv hz
  exact Exists.elim hv fun S hh => not_lt.mpr (hg (ofMat T) (offsets T v) hz S hh.1 hh.2.1).2 hh.2.2

end EllipsoidFitting.CriticalCLT.Offset
