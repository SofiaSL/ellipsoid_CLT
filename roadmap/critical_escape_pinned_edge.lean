import roadmap.critical_escape_paired_rows
import roadmap.critical_escape_sparse_quarter
import roadmap.critical_recovered_edge

/-! # Full-horizon random escape and the retained edge from the minimum-deficit incidence count

Every live deficit-two term has at most 24 incidences left after the head
moments. Its fourth trace costs twelve powers of the degree scale and the
sum of norms costs four more. The higher deficits are already summable
throughout this degree range. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

/-- An effective incidence ceiling on surviving terms recovers the entire
absolute deficit-two mass from the corresponding filtered sum. -/
theorem minimum_fourth_eq_head_bound {k d m n : ℕ} (hd : 0 < d) (f : DerivationTree →₀ ℝ)
    (hpin : ∀ (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))), collisionFourthTerm d m C X ≠ 0 →
      dimensionDeficit X.trees X.pattern = 2 →
      profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ k) :
    (∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)),
      if (dimensionDeficit X.trees X.pattern).toNat=2 then |collisionFourthTerm d m C X| else 0) =
      sparseMinimumFourthWithHeads 3 k d m n f := by
  unfold sparseMinimumFourthWithHeads
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro X _
  by_cases hzero : collisionFourthTerm d m C X = 0
  · simp [hzero]
  by_cases hz : (dimensionDeficit X.trees X.pattern).toNat=2
  · have hpos := collisionFourthTerm_deficit hd C X hzero
    have he := hpin C X hzero (by omega)
    simp only [hz, he, and_self, ite_true]
  · simp [hz]

/-- A bound on effective incidences at deficit two gives cumulative random
escape when its volume power and four horizon powers fit in one dimension. -/
theorem calibrated_positive_random_escape_of_incidence_ceiling {k : ℕ} (hk : k ≤ 30) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hu : ε < 1/2)
    (hhigh : exponent ε < 1/11) (hdegree : ((k:ℝ)/2+4)*exponent ε < 1)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hpin : ∀ {d n : ℕ}, let f := retainedWith ε c (witness hε hu).size d
      ∀ (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))), collisionFourthTerm d (m d) C X ≠ 0 →
        dimensionDeficit X.trees X.pattern = 2 → profileIncidencesWithHeads 3 (nativePinMembership (p:=X.pattern) (alternatingFlip 2)) ≤ k) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  have hk' : (0:ℝ) < (k:ℝ)/2+4 := by positivity
  have hdv : exponent ε < min (1/11) (1/((k:ℝ)/2+4)) :=
    lt_min hhigh ((lt_div_iff₀' hk').mpr hdegree)
  obtain ⟨p,hκ,hp⟩ := exists_between hdv
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hp
  have hpk := (lt_div_iff₀' hk').mp hp₂
  obtain ⟨a,ha,hap⟩ := exists_between hκ
  have hS := calibrated_escape_schedule_bounds hε hu ha
  have hJ : ∀ᶠ d : ℕ in atTop, (levels ε d:ℝ) ≤ (d:ℝ)^a := hS.mono fun d h =>
    (Nat.cast_le.mpr ((Nat.le_succ (levels ε d)).trans (le_max_right ..))).trans h.1
  have hfour := calibrated_higher_deficit_fourth hε hu fam hκ hp₁
  have hbudget : exponent ε*(1/2)*(k:ℝ)+4*p < 1 := by
    have hm := mul_le_mul_of_nonneg_right hκ.le (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [hm,hpk]
  apply escape_of_fourth_power _ hρ hap hJ
  filter_upwards [hfour,calibrated_sparse_minimum_fourth_of_budget (le_refl 3) hk hε hu
    ((exponent_pos hu).trans hκ).le
    hbudget fam,eventually_ge_atTop (1:ℕ)] with d hh hm hd n hn
  apply (native_fourth_le_minimum_add_higher hd _).trans
  rw [minimum_fourth_eq_head_bound hd _ hpin]
  exact (add_le_add (hm n hn) (hh n hn)).trans_eq (by ring)

/-- At degree exponent below one sixteenth the full retained random
collisions have vanishing cumulative norm over all positive escape locations. -/
theorem calibrated_positive_random_escape_of_pins {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hu : ε < 1/2)
    (hdegree : exponent ε < 1/16) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      ∑s ∈ Finset.Ico 1 (levels ε d), ‖randomCollisionPart (retainedWith ε c (witness hε hu).size d) s v‖ ≤ ρ) := by
  apply calibrated_positive_random_escape_of_incidence_ceiling (by decide : 24 ≤ 30) hρ hε hu
    (by linarith) (by norm_num; linarith) fam
  intro d n f C X hlive hz
  exact live_paired_effective_incidences_le (z:=2) C X hlive hz

/-- The full retained matrix of each calibrated witness obeys its edge
bound whenever `1/616 < κ < 1/16`. -/
theorem calibrated_retained_edge_of_pins {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hlower : 1 < 616*exponent ε) (hdegree : exponent ε < 1/16)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (evaluate v (retainedWith ε c (witness hε hu).size d)) (2+edgeMargin ε d)) :=
  calibrated_retained_edge_of_random hε hu hlower fam
    (calibrated_positive_random_escape_of_pins (by norm_num) hε hu hdegree fam)

end EllipsoidFitting.Roadmap.ProfileEscape
