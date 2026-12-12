import roadmap.critical_escape_centered_head_payment
import roadmap.critical_escape_anchored_edge

/-! # Full-tree random escape on polynomial prefixes of the horizon

For degree exponent κ and location exponent β, four powers of the number of
locations and seven powers of the realized volume suffice when `4β + 7κ < 1`.
The suffix localization error is controlled on the full horizon. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalTasks
open private suffix_fourth_le_bounded_add_volume from roadmap.critical_escape_localized_tail
open private suffix_low_le_volume_strata from roadmap.critical_escape_anchored_edge

private theorem prefix_power_sum {β p : ℝ} (hp : β < p) :
    Tendsto (fun d : ℕ => ∑ _s∈Finset.Ico 2 ⌊(d:ℝ)^β⌋₊, (d:ℝ)^(-p)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun _ _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  simp only [Finset.sum_const,nsmul_eq_mul,Function.comp_apply]
  have hc : (Finset.Ico 2 ⌊(d:ℝ)^β⌋₊).card ≤ ⌊(d:ℝ)^β⌋₊ := by simp [Nat.card_Ico]
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity)))
    (Real.rpow_nonneg (Nat.cast_nonneg d) (-p))).trans_eq
  rw [← Real.rpow_add (by exact_mod_cast hd : 0 < (d:ℝ))]
  congr 1
  ring

/-- On both endpoint families the sum of the full random collision norms at
locations `2 ≤ s < d^β` tends to zero in probability for `β ≤ κ` and `4β+7κ < 1`. -/
theorem calibrated_early_escape_of_head_payment {ε β ρ : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) (hr : 0 < ρ) (hβ : 0 ≤ β) (hβκ : β ≤ exponent ε)
    (hbudget : 4*β+7*exponent ε < 1)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s∈Finset.Ico 2 ⌊(d:ℝ)^β⌋₊, ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  let f := retainedWith ε c (witness hε hu).size
  let N (d : ℕ) := suffixVolumeCap ε d ((witness hε hu).size d)
  let J (d : ℕ) := ⌊(d:ℝ)^β⌋₊
  obtain ⟨a,ha,ham⟩ := exists_between (lt_min (by unfold exponent; linarith : exponent ε < 1/6)
    (by linarith : exponent ε < (1-4*β)/7))
  obtain ⟨ha6,haβ⟩ := lt_min_iff.mp ham
  obtain ⟨p,hβp,hpm⟩ := exists_between (lt_min (hβκ.trans_lt ha) (by linarith : β < (1-7*a)/4))
  obtain ⟨hpa,hp₀⟩ := lt_min_iff.mp hpm
  have hJ : ∀ᶠ d : ℕ in atTop, J d ≤ levels ε d := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hK : (J d:ℝ) ≤ degree ε d := (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans
      ((Real.rpow_le_rpow_of_exponent_le h1 hβκ).trans (degree_bounds hu hd).1)
    exact (Nat.cast_le.mp hK).trans ((by omega : degree ε d ≤ 12*degree ε d+2).trans (polynomialEscapeLength_ge _ _))
  have hsmall : ∀ᶠ d : ℕ in atTop, ∀ z∈Finset.Icc 2 6, ∀n,
      volumeStratumFourth z d (m d) n (N d) (f d) ≤ (d:ℝ)^(-4*p) := by
    apply (eventually_all_finset _).mpr
    intro z hz
    obtain ⟨hz₂,hz₆⟩ := Finset.mem_Icc.mp hz
    have hpow : 4*p+((6*z+2:ℕ):ℝ)/2*a < (z:ℝ)-1 := by
      interval_cases z <;> norm_num <;> linarith
    simpa only [volume_stratum_eq_head_payment (by omega : 0 < z)] using
      calibrated_neighbor_sparse_volume_fourth_at_scale hz₂ hz₆ hε hu fam ha (by linarith) hpow
  have hlim : Tendsto (fun d : ℕ => ∑ _s∈Finset.Ico 2 (J d), 2*(d:ℝ)^(-p)) atTop (𝓝 0) := by
    simpa only [J,←Finset.mul_sum,mul_zero] using (prefix_power_sum hβp).const_mul 2
  have hρ := half_pos hr
  have hsuf : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑ s∈Finset.Ico 2 (J d), ‖suffixCostCollision ε (f d) (s-2) v‖ ≤ ρ/2) := by
    apply polynomialWitness.feedback_good_of_rate
      (r:=fun d => ENNReal.ofReal (((∑ _s∈Finset.Ico 2 (J d),2*(d:ℝ)^(-p))/(ρ/2))^4))
    · simpa using ENNReal.tendsto_ofReal ((hlim.div_const (ρ/2)).pow 4)
    filter_upwards [hsmall,hJ,calibrated_profile_inputs hε hu fam,calibrated_volume_large_fourth hε hu fam ha ha6]
      with d hb hJ ⟨hd,_,_,_,hcut,_,_⟩ htail
    have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    apply gaussian_trace_escape_failure _ (fun s => suffixCostCollision ε (f d) (s-2)) hρ
      (fun _ => 2*(d:ℝ)^(-p)) (fun _ _ => by positivity)
    · intro s _
      apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      exact IsPolyFn.sum _ fun k _ => (suffixCostCollision_isPolyFn _ _ _ i k).mul (suffixCostCollision_isPolyFn _ _ _ j k)
    · intro s hloc
      obtain ⟨hs2,hsl⟩ := Finset.mem_Ico.mp hloc
      have hn : s-2+2 < levels ε d := by omega
      apply (suffix_fourth_le_bounded_add_volume hd (f d) hcut hn).trans
      have hlow := (suffix_low_le_volume_strata (f d) hcut hn).trans
        (Finset.sum_le_sum fun z hz => hb z hz (s-2+1))
      rw [Finset.sum_const,show (Finset.Icc 2 6).card=5 by decide,nsmul_eq_mul] at hlow
      apply (add_le_add hlow ((htail (s-2+1)).trans (Real.rpow_le_rpow_of_exponent_le hd1
        (by linarith : -4*a ≤ -4*p)))).trans
      change 5*(d:ℝ)^(-4*p)+(d:ℝ)^(-4*p) ≤ (2*(d:ℝ)^(-p))^4
      rw [show (d:ℝ)^(-4*p)=((d:ℝ)^(-p))^4 by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]; congr 1; ring]
      nlinarith only [pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) (-p)) 4]
  apply (hsuf.and (calibrated_suffix_cost_sum hε hu hs fam)).mono
  have herr : Tendsto (fun d : ℕ => 3/(d:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hJ,herr.eventually_le_const hρ] with d hj he v hv
  let A := fun s => randomCollisionPart (f d) s v
  let B := fun s => suffixCostCollision ε (f d) (s-2) v
  have hsub : Finset.Ico 2 (J d) ⊆ Finset.Ico 2 (levels ε d) :=
    fun _ hi => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le hj⟩
  have hdif := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun s => ‖A s-B s‖) hsub
    (fun _ _ _ => norm_nonneg _)).trans (hv.2.trans he)
  have htotal := Finset.sum_le_sum (s:=Finset.Ico 2 (J d)) (fun s _ => norm_le_norm_sub_add (A s) (B s))
  rw [Finset.sum_add_distrib] at htotal
  exact htotal.trans ((add_le_add hdif hv.1).trans_eq (by ring))

end EllipsoidFitting.Roadmap.ProfileEscape
