import roadmap.critical_escape_localized_tail

/-! # Deficit thresholds for the localized escape bound

For each cutoff `2 ≤ q ≤ 7`, the absolute fourth-trace terms of deficit
at least `q` are summable through all escape levels whenever the degree
exponent satisfies `(3q+13)κ < q-1`. In this range only the signed
contribution from deficits strictly below `q` needs a further estimate. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins HorizontalTasks
open private eventually_scaled_power from roadmap.critical_escape_minimum_stratum
open private eventually_power_cap from roadmap.critical_profile_escape_rate

/-- Absolute contribution from every deficit at or above the chosen threshold,
uniformly in word length. Taking fourth roots gives a per-level bound `d^(-p)`. -/
theorem calibrated_volume_fourth_from {q : ℕ} (hq : 2 ≤ q) (hq7 : q ≤ 7)
    {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) (hκ : exponent ε < p)
    (hp : (3*(q:ℝ)+13)*p < (q:ℝ)-1) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, volumeTailFourth q d (m d) n
      (suffixVolumeCap ε d ((witness hε hu).size d)) (retainedWith ε c (witness hε hu).size d) ≤ (d:ℝ)^(-4*p) := by
  let N := fun d => suffixVolumeCap ε d ((witness hε hu).size d)
  let B := recoveredProfileConstant
  have hB : 0 ≤ B := by unfold B recoveredProfileConstant; positivity
  have hN := calibrated_suffix_volume_le_rpow hε hu hκ
  have h4 : 4*p < 1 := by interval_cases q <;> norm_num at hp <;> linarith only [hp]
  have hdim := eventually_power_cap (N:=N) 1 16 (by norm_num; linarith only [h4] : (1:ℝ)*p<1) hN
  have hcap := eventually_power_cap (N:=N) 4 (2*B) (by exact_mod_cast h4 : (4:ℝ)*p<1) hN
  have hq' : (1:ℕ) ≤ q := by omega
  have hpow : p*((3*q+9:ℕ):ℝ)-((q-1:ℕ):ℝ) < -4*p := by
    rw [Nat.cast_sub hq']
    push_cast
    linarith only [hp]
  let C := (2:ℝ)^(q-2)*B^(q+3)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hrate := eventually_scaled_power (X:=N) (2*C) (3*q+9) (q-1) hpow hN
  filter_upwards [calibrated_profile_inputs hε hu fam,hdim,hcap,hrate] with d inputs hdN hc h n
  obtain ⟨hd,hm,hdm,hf,hs,hv,_⟩ := inputs
  have hdN' : 16*N d ≤ d := by rw [pow_one] at hdN; exact_mod_cast hdN
  have hnone : 1 ≤ N d := by apply Nat.one_le_ceil_iff.mpr; unfold wordCostBudget; positivity [witnessCutoff_pos]
  let A := C * (N d:ℝ)^(3*q+9)/(d:ℝ)^(q-1)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  apply (volume_fourth_of_sorted_strata (q:=q) (r:=2) (n:=n) hd _ hs hq hA ?_).trans
    ((show 2*A=(2*C)*(N d:ℝ)^(3*q+9)/(d:ℝ)^(q-1) by dsimp only [A]; ring).trans_le h)
  intro z hz
  exact volume_sorted_geometric_from hd hnone hm (hdN'.trans hdm) hdN' (by unfold aspect; positivity)
    (show (m d:ℝ)/(d:ℝ)^2 ≤ aspect d (m d)/2 by unfold aspect; apply le_of_eq; ring)
    _ hf hv hc hq hq7 hz

/-- A cumulative fourth-root budget for just the signed deficits
`2 ≤ δ < q` suffices for the true full-horizon escape collision. -/
theorem calibrated_escape_of_suffix_below_threshold {q : ℕ} (hq : 2 ≤ q) (hq7 : q ≤ 7)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hsε : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hκ : (3*(q:ℝ)+13)*exponent ε < (q:ℝ)-1)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico 2 (levels ε d), 0 ≤ b d s ∧
      suffixBelowFourth q ε d (m d) (s-2) (retainedWith ε c (witness hε hu).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d => ∑s ∈ Finset.Ico 2 (levels ε d), b d s) atTop (𝓝 0)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  have hp : 0 < 3*(q:ℝ)+13 := by positivity
  obtain ⟨p,hlo,hhi⟩ := exists_between ((lt_div_iff₀ hp).mpr ((mul_comm ..).trans_lt hκ))
  exact calibrated_escape_of_suffix_tail hε hu hsε fam hlo
    (calibrated_volume_fourth_from hq hq7 hε hu fam hlo (by linarith only [(lt_div_iff₀ hp).mp hhi])) b hb hlim

end EllipsoidFitting.Roadmap.ProfileEscape
