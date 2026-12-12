import roadmap.critical_first_complete_minimum
import roadmap.critical_first_row_sharing_window

/-! # The seven-fourths window after summing every first minimum

Only positive excess and later activation enter the remaining horizontal
hypothesis. The minimum contribution is controlled uniformly by its
original dimensional factor on the fitting and refutation samples. -/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window
private noncomputable abbrev power : ℝ := 201/100

/-- Remaining horizontal estimates at power 201/100. -/
def ExcessAndLaterEstimates (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε c S d
    let g := f.filter (HorizontalTasks.cappedTree ε d)
    let T := firstMomentTreeCutoff d
    firstSelectedExcessCircleCount d g (firstAdaptiveColumnsResidual power ε d T) ≤ C*(d:ℝ)^(7547/4800:ℝ) ∧
      LaterActivationWordsAt power C ε d (m d) f

/-- The 7/4 window follows from the positive-excess, later activation,
transverse vertical and unit-prefix estimates, with no first-minimum test. -/
theorem seven_fourths_of_excess_later_and_vertical
    (horiz : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) ExcessAndLaterEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (unit : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.UnitPrefixPower) :
    CriticalWindow (1/4) := by
  have hp : 2 < power := by norm_num [power]
  let τ := sevenFourthsMomentSlack power
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hu : τ < 1/2 := by dsimp [τ]; linarith
  apply seven_fourths_of_row_sharing_minimum _ base unit
  intro m c fam
  obtain ⟨C,hC,hh⟩ := horiz fam
  obtain ⟨B,hB,minimum⟩ := calibrated_first_complete_minimum hτ hu fam
  let K := max B C
  have hCK : C ≤ K := le_max_right ..
  refine ⟨K,hC.trans hCK,?_⟩
  filter_upwards [minimum,hh,eventually_ge_atTop (1:ℕ)] with d hm hh hd
  let f := retainedWith τ c (witness hτ hu).size d
  let keep := HorizontalTasks.cappedTree τ d
  let g := f.filter keep
  let T := firstMomentTreeCutoff d
  let b := ⌊(d:ℝ)^(3-power)⌋₊
  let P := firstRowSharingMinimum (firstBalancedStemResidualAt d b)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd'
  obtain ⟨excess,later⟩ := hh
  refine ⟨?_,excess.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)),?_⟩
  · have minsel (ts) : P ts ⊆ minimumNativePatterns (q:=4) (n:=0) ts :=
      Finset.sdiff_subset.trans ((firstBalancedStemResidualAt_subset d b ts).trans (Finset.filter_subset _ _))
    have paid := (abs_le.mp (hm keep T P minsel)).2
    change firstSelectedMinimum τ d (m d) T g P ≤ K*(d:ℝ)^(-power)
    apply paid.trans
    calc B/(d:ℝ)^3 = B*(d:ℝ)^(-(3:ℝ)) := by rw [Real.rpow_neg hz.le,Real.rpow_ofNat,div_eq_mul_inv]
         _ ≤ K*(d:ℝ)^(-power) := mul_le_mul (le_max_left ..)
           (Real.rpow_le_rpow_of_exponent_le hd' (by norm_num [power]))
           (Real.rpow_nonneg hz.le _) (hB.trans (le_max_left ..))
  · intro n hn hD
    exact (later n hn hD).imp
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))
      (fun h => h.trans (mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hz.le _)))

end EllipsoidFitting.Roadmap
