import roadmap.critical_recovered_fourth
import roadmap.critical_profile_escape_rate

/-! # Cumulative random collision at polynomial degrees below one nineteenth

Both calibrated witnesses satisfy the escape budget at every fixed degree
exponent below one nineteenth. The proof applies the complete fourth-moment
estimate with one common bound on the tree cutoff and the escape horizon. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalJoin HorizontalPins

/-- Uniform absolute fourth-moment bound at every positive collision location
through the given schedule. Both cutoffs enter the same scale. -/
theorem recovered_fourth_on_schedule {m S J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop, ((max (S d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ)
    (hinputs : ∀ᶠ d : ℕ in atTop, 0 < d ∧ d^2 ≤ 8*m d ∧ d ≤ m d ∧
      (∀t∈(f d).support,Cactus.Proper t) ∧ (∀t∈(f d).support,t.cost ≤ S d) ∧
      VerticalTailVariance.orderedMass (aspect d (m d)) (f d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (f d) ≤ M₀) :
    ∀ᶠ d : ℕ in atTop, ∀ n, n+1 < J d →
      (∑ C : Fin 4 → Bool, ∑ W : SupportedOriginalWickInput (f d) (4*(n+2)),
        |collisionFourthTerm d (m d) C W|) ≤
        (2*recoveredTiltedConstant M₀)*((max (S d) (J d+1):ℕ):ℝ)^15/d := by
  let H := fun d => max (S d) (J d+1)
  let B := degreeBudgetBase recoveredProfileConstant
  have hD := eventually_tilted_cap (H:=H) (max (2*B) 48) hκ hH
  filter_upwards [hinputs,hD] with d ⟨hd,hm,hdm,hf,hs,hv,hM⟩ hcap n hn
  let N := 2*((n+1)*S d)+1
  have hH₁ : 1 ≤ H d := Nat.le_max_right _ _ |>.trans' (by omega)
  have hH₁' : (1:ℝ) ≤ H d := by exact_mod_cast hH₁
  have hS : S d ≤ H d := Nat.le_max_left ..
  have hlen : n+1 ≤ H d := hn.le.trans (Nat.le_succ _ |>.trans (Nat.le_max_right ..))
  have hprod := Nat.mul_le_mul hlen hS
  have hN : N ≤ 3*(H d)^2 := by
    dsimp only [N]
    rw [pow_two]
    have hpos := Nat.mul_pos hH₁ hH₁
    omega
  have hNH : (N:ℝ) ≤ 3*(H d:ℝ)^2 := by exact_mod_cast hN
  have hpow : 0 ≤ (H d:ℝ)^19 := by positivity
  have hdN : 16*N ≤ d := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right (2*B) (48:ℝ)) hpow).trans hcap
    have hpow' := pow_le_pow_right₀ hH₁' (by decide : 2 ≤ 19)
    exact_mod_cast (show 16*(N:ℝ) ≤ (d:ℝ) by linarith only [h,hpow',hNH])
  have h := recovered_tilted_fourth_bound hd hm (hdN.trans hdm) hdN
    (show 0 ≤ aspect d (m d) by unfold aspect; positivity) (by apply le_of_eq; unfold aspect; ring) (f d)
    hf hs hv hM₀ hM (le_refl N) hH₁' (by exact_mod_cast hS) (by exact_mod_cast hlen) hNH
    ((mul_le_mul_of_nonneg_right (le_max_left (2*B) 48) hpow).trans hcap)
  exact h.trans_eq (by ring)

/-- A signed coefficient family of bounded second tree-cost moment meets the
escape budget whenever its horizon and tree cutoff are at most `d^κ` and
`19κ < 1`. All norms refer to the same Gaussian sample. -/
theorem escape_good_of_cost_and_length_at {skip : ℕ} {radius : ℝ} (hr : 0 < radius) {m S J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop, ((max (S d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ)
    (hinputs : ∀ᶠ d : ℕ in atTop, 0 < d ∧ d^2 ≤ 8*m d ∧ d ≤ m d ∧
      (∀t∈(f d).support,Cactus.Proper t) ∧ (∀t∈(f d).support,t.cost ≤ S d) ∧
      VerticalTailVariance.orderedMass (aspect d (m d)) (f d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (f d) ≤ M₀) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico (skip+1) (J d), ‖randomCollisionPart (f d) s v‖ ≤ radius) := by
  let H := fun d => max (S d) (J d+1)
  have hC := recoveredTiltedConstant_nonneg M₀
  have hJ : ∀ᶠ d : ℕ in atTop,(J d:ℝ) ≤ (d:ℝ)^κ := by
    filter_upwards [hH] with d h
    exact le_trans (by exact_mod_cast (show J d ≤ H d by dsimp only [H]; omega)) h
  apply escape_good_of_tilted_rate_at (skip:=skip) hr (H:=H) f (mul_nonneg (by norm_num : 0≤(2:ℝ)) hC) hκ hJ hH
  filter_upwards [recovered_fourth_on_schedule f hM₀ hκ hH hinputs] with d h n hn
  exact h n (Finset.mem_Ico.mp hn).2

/-- The one-eighth budget used by the calibrated escape detector. -/
theorem escape_good_of_cost_and_length {m S J : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {κ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hκ : 19*κ < 1)
    (hH : ∀ᶠ d : ℕ in atTop, ((max (S d) (J d+1):ℕ):ℝ) ≤ (d:ℝ)^κ)
    (hinputs : ∀ᶠ d : ℕ in atTop, 0 < d ∧ d^2 ≤ 8*m d ∧ d ≤ m d ∧
      (∀t∈(f d).support,Cactus.Proper t) ∧ (∀t∈(f d).support,t.cost ≤ S d) ∧
      VerticalTailVariance.orderedMass (aspect d (m d)) (f d) ≤ 1 ∧
      FiniteForcing.costMoment (aspect d (m d)) (f d) ≤ M₀) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (J d), ‖randomCollisionPart (f d) s v‖ ≤ 1/8) :=
  escape_good_of_cost_and_length_at (skip:=1) (by norm_num) f hM₀ hκ hH hinputs

/-- On a calibrated sample the signed random collision fits any fixed
positive radius, including the first location, up to the full escape depth. -/
theorem calibrated_positive_random_escape {radius : ℝ} (hr : 0 < radius)
    {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hdegree : exponent ε < 1/19)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ radius) := by
  obtain ⟨α,hα,hα'⟩ := exists_between hdegree
  apply escape_good_of_cost_and_length_at (skip:=0) hr (S:=(witness hε hu).size) _
    (by norm_num : (0:ℝ) ≤ 300000000) (κ:=α) (by linarith)
  · exact (calibrated_escape_schedule_bounds hε hu hα).mono (fun _ h => h.1)
  · exact calibrated_profile_inputs hε hu fam

/-- The escape component of the near-critical window for the actual
primal and dual coefficients, at full tree cost and the full logarithmic
escape horizon, throughout the intermediate degree range. -/
theorem calibrated_escape_random_tail_of_degree {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hdegree : exponent ε < 1/19) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 2 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ 1/8) := by
  obtain ⟨α,hα,hα'⟩ := exists_between hdegree
  apply escape_good_of_cost_and_length (S:=(witness hε hu).size) _ (by norm_num : (0:ℝ) ≤ 300000000) (κ:=α)
    (by linarith)
  · exact (calibrated_escape_schedule_bounds hε hu hα).mono (fun _ h => h.1)
  · exact calibrated_profile_inputs hε hu fam

end EllipsoidFitting.Roadmap.ProfileEscape
