import roadmap.critical_escape_neighbor_fourth
import roadmap.critical_escape_head_budget

/-! # Calibrated absolute estimates with the four compulsory tail discounts -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private tree_size_le_suffix_cap third_cost_nonneg from roadmap.critical_escape_head_budget
open private eventually_power_cap from roadmap.critical_profile_escape_rate

/-- The volume exponent and the fourth-root decay exponent may be chosen independently. -/
theorem calibrated_neighbor_sparse_volume_fourth_at_scale {z k : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p a : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < a) (ha : a < 1)
    (hbudget : (4*p+(k:ℝ)/2*a) < (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, neighborSparseVolumeFourth z k d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let t := (z:ℝ)-1-(4*p+(k:ℝ)/2*a)
  have ht : 0 < t := sub_pos.mpr hbudget
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have hdim := eventually_power_cap (N:=N) 1 16 (by simpa only [one_mul] using ha : (1:ℝ)*a<1) hN
  filter_upwards [calibrated_profile_inputs hε hu fam,calibrated_third_cost hε hu fam,hN,hdim,
    eventually_cubic_cost_price hε hu ht multiProfileConstant] with d ⟨hd,hm,hdm,hf,hs,hv,_⟩ hM hN hdim hC n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hNd : 16*N d ≤ d := by rw [pow_one] at hdim; exact_mod_cast hdim
  have hone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  have he := sparse_neighbor_stratum_fourth (n:=n) (k:=k) hd hone hm (hNd.trans hdm) hNd
    (by unfold aspect; positivity) (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hs hv hz2 hz6 (tree_size_le_suffix_cap ..) (third_cost_nonneg _) hM
  apply he.trans
  apply (div_le_div_of_nonneg_right (mul_le_mul hC (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hN) k)
    (by positivity) (by positivity)) (by positivity : 0 ≤ (d:ℝ)^(z-1))).trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hd'.le,←Real.rpow_mul_natCast hd'.le,←Real.rpow_add hd',
    ←Real.rpow_natCast (d:ℝ) (z-1),←Real.rpow_sub hd',Nat.cast_sub (by omega : 1≤ z),Nat.cast_one]
  congr 1
  dsimp only [t]; ring

/-- At any positive deficit the neighbor cutoff includes every nonzero term. -/
theorem volume_stratum_fourth_eq_neighbor_sparse {z : ℕ} (hz : 0 < z) (d m n N : ℕ)
    (f : DerivationTree →₀ ℝ) :
    volumeStratumFourth z d m n N f = neighborSparseVolumeFourth z (6*z+8) d m n N f := by
  unfold volumeStratumFourth neighborSparseVolumeFourth
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases h : collisionFourthTerm d m C X = 0
  · simp [h]
  by_cases hfit : everyGroupVolume N (alternatingFlip 2) X.trees
  · by_cases he : (dimensionDeficit X.trees X.pattern).toNat=z
    · have hh : dimensionDeficit X.trees X.pattern=z := by omega
      have hb := live_paired_effective_incidences_le C X h hh
      have hcut : tailNeighborExponent X.pattern (alternatingFlip 2) ≤ 6*z+8 := by
        unfold tailNeighborExponent; omega
      simp [hfit,he,hcut]
    · simp [he]
  · simp [hfit]

/-- For each bounded deficit the complete stratum pays ten volume powers at
deficit two and three additional powers per additional deficit. -/
theorem calibrated_volume_stratum_fourth_with_boundary_neighbors {z : ℕ} (hz2 : 2 ≤ z) (hz6 : z ≤ 6)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hp : (3*(z:ℝ)+8)*p ≤ (z:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeStratumFourth z d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  obtain ⟨q,hq,hqp⟩ := exists_between hκ
  have hq1 : q < 1 := by interval_cases z <;> norm_num at hp <;> linarith
  have hcost : 4*p+((6*z+8:ℕ):ℝ)/2*q < (z:ℝ)-1 := by
    push_cast
    have h := mul_lt_mul_of_pos_left hqp (show (0:ℝ) < 3*z+4 by positivity)
    linarith only [h,hp]
  simpa only [volume_stratum_fourth_eq_neighbor_sparse (by omega : 0< z)] using
    calibrated_neighbor_sparse_volume_fourth_at_scale (k:=6*z+8) hz2 hz6 hε hu fam hq hq1 hcost

end EllipsoidFitting.Roadmap.ProfileEscape
