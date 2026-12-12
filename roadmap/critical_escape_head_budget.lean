import roadmap.critical_escape_dense_deficits

/-! # Localized fourth moments with the cubic cost of each head

For each bounded deficit, the one-letter moment in a source group pays for
up to three incidences. At the calibrated sample sizes the corresponding
fourth-trace estimate costs only a logarithmic factor beyond the power of
the remaining incidences. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private eventually_power_cap from roadmap.critical_profile_escape_rate

private theorem third_cost_nonneg (K : ℕ) : 0 ≤ thirdCostBound K := by
  unfold thirdCostBound
  have h := Real.log_nonneg (show 1 ≤ 12*(K:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) K])
  positivity

/-- The four cubic moments and the fixed profile constant fit in any
positive power of the dimension. -/
theorem eventually_cubic_cost_price {ε t : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (ht : 0 < t) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C*(1+thirdCostBound (degree ε d))^4 ≤ (d:ℝ)^t := by
  let u := t/9
  have hu' : 0 < u := by dsimp [u]; positivity
  have hg := ((tendsto_rpow_atTop hu').comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max C 2)
  filter_upwards [hg,thirdCostBound_eventually_le_rpow hε hu hu',eventually_ge_atTop (1:ℕ)] with d hg hm hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : C ≤ (d:ℝ)^u := (le_max_left ..).trans hg
  have hx : 2 ≤ (d:ℝ)^u := (le_max_right ..).trans hg
  have hM := third_cost_nonneg (degree ε d)
  have hsum : 1+thirdCostBound (degree ε d) ≤ (d:ℝ)^(u+u) := by
    rw [Real.rpow_add hd']
    nlinarith only [hm,hx,mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hd'.le u)]
  apply (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hsum 4) (by positivity) (by positivity)).trans_eq
  rw [←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd']
  congr 1
  dsimp only [u]; ring

private theorem tree_size_le_suffix_cap (ε : ℝ) (d S : ℕ) : S ≤ suffixVolumeCap ε d S := by
  have hh : (S:ℝ) ≤ 2*(2*(S:ℝ)+wordCostBudget ε d (levels ε d))+1 := by
    have h : 0 ≤ wordCostBudget ε d (levels ε d) := by unfold wordCostBudget; positivity [witnessCutoff_pos]
    linarith only [h,Nat.cast_nonneg (α:=ℝ) S]
  exact Nat.cast_le.mp (hh.trans (Nat.le_ceil _))

/-- With `k` incidences left after paying for the heads, the absolute
localized Wick sum in a bounded deficit has a summable fourth-root budget
whenever `(4+k/2)p < z-1` and `p` exceeds the degree exponent. -/
theorem calibrated_head_sparse_volume_fourth {z k : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p) (hp : p < 1)
    (hbudget : (4+(k:ℝ)/2)*p < (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀n : ℕ, sparseVolumeFourthWithHeads 3 z k d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let t := (z:ℝ)-1-(4+(k:ℝ)/2)*p
  have ht : 0 < t := sub_pos.mpr hbudget
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by simpa only [one_mul] using hp : (1:ℝ)*p<1) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam,hN,hdim,
    eventually_cubic_cost_price hε hu ht sparseVolumeConstant]
    with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM hN hdim hC n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hNd : 16*N d ≤ d := by rw [pow_one] at hdim; exact_mod_cast hdim
  have hone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  have he := sparse_volume_fourth_bound_with_heads (n:=n) (k:=k) hd hone hm (hNd.trans hdm) hNd
    (by unfold aspect; positivity) (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv hz2 hz6 (by decide : 3 ≤ 3) (tree_size_le_suffix_cap ..) (third_cost_nonneg _) hM
  apply he.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hN) k)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (d:ℝ)^(z-1))).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd'.le,←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd',
    ←Real.rpow_natCast (d:ℝ) (z-1),←Real.rpow_sub hd',Nat.cast_sub (by omega : 1≤ z),Nat.cast_one]
  congr 1
  dsimp only [t]; ring

end EllipsoidFitting.Roadmap.ProfileEscape
