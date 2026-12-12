import roadmap.critical_escape_neighbor_scale
import roadmap.critical_escape_quarter_incidence_horizon

/-! # Whole-horizon and early-location bounds with the stronger tail budget -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
  VerticalTailVariance HorizontalTasks
open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The absolute fourth-root decay exceeds any strict location exponent
`δ < (24-k)/96`, uniformly over the quartic locations. -/
theorem calibrated_quarter_neighbor_decay {k : ℕ} (hk : k ≤ 22) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcost : 96*δ+(k:ℝ) < 24) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∃ p : ℝ, δ < p ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, neighborSparseVolumeFourth 2 k d (m d) n
      (suffixVolumeCap (1/4) d ((witness (ε:=1/4) (by norm_num) (by norm_num)).size d))
      (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (d:ℝ)^(-4*p) := by
  let t := (24-96*δ-(k:ℝ))/1000
  have ht : 0< t := by dsimp [t]; linarith
  have hk' : (k:ℝ) ≤ 22 := by exact_mod_cast hk
  refine ⟨δ+t,by linarith,?_⟩
  apply calibrated_neighbor_sparse_volume_fourth_at_scale (by decide) (by decide)
    (by norm_num) (by norm_num) fam (a:=1/12+t) (by norm_num [exponent]; linarith)
  · dsimp [t]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  · have hkt := mul_le_mul_of_nonneg_right hk' ht.le
    push_cast
    dsimp [t] at hkt ⊢
    nlinarith only [hcost,hkt]

/-- A single decay rate controls both ways of paying the same sector. -/
theorem calibrated_quarter_best_decay {k : ℕ} (hk : k ≤ 22) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcost : 96*δ+(k:ℝ) < 24) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    ∃ p : ℝ, δ < p ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, bestSparseVolumeFourth 2 k d (m d) n
      (suffixVolumeCap (1/4) d ((witness (ε:=1/4) (by norm_num) (by norm_num)).size d))
      (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ 2*(d:ℝ)^(-4*p) := by
  obtain ⟨p,hp,hp'⟩ := calibrated_quarter_incidence_decay hk hδ hcost fam
  obtain ⟨q,hq,hq'⟩ := calibrated_quarter_neighbor_decay hk hδ hcost fam
  refine ⟨min p q,lt_min hp hq,?_⟩
  filter_upwards [hp',hq',eventually_ge_atTop (1:ℕ)] with d hd he hd1 n
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd1
  apply (bestSparseVolumeFourth_le ..).trans
  rw [two_mul]
  exact add_le_add ((hd n).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left p q])))
    ((he n).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_right p q])))

/-- On the full quarter horizon all deficit-two sectors with at most nineteen raw
head-adjusted incidences, or at most fifteen after pricing exceptional endpoints,
have summable absolute fourth roots. -/
theorem calibrated_quarter_neighbor_full_horizon {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∃ p : ℝ, 1/12 < p ∧
      Tendsto (fun d : ℕ => ∑_s∈Finset.Ico 2 (levels (1/4) d), 2*(d:ℝ)^(-p)) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, bestSparseVolumeFourth 2 15 d (m d) n
        (suffixVolumeCap (1/4) d (S d)) (f d) ≤ (2*(d:ℝ)^(-p))^4 := by
  intro S f
  obtain ⟨p,hp,he⟩ := calibrated_quarter_best_decay (k:=15) (δ:=1/12) (by decide) (by norm_num) (by norm_num) fam
  refine ⟨p,hp,?_,?_⟩
  · simp only [←Finset.mul_sum]
    simpa using (escape_length_decay (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2)
      (by norm_num [exponent]; exact hp)).const_mul 2
  · filter_upwards [he] with d hd n
    apply (hd n).trans
    rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    have h : -4*p = (-p)*(4:ℕ) := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end EllipsoidFitting.Roadmap.ProfileEscape
