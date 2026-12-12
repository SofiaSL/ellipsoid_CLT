import roadmap.critical_matching_columns_window
import roadmap.critical_vertical_cost_leaf_blocks

/-! # The first positive excess with five initial row addresses

The reduced row extension cost raises the positive-excess column allowance
to 7547/4800 on the 201/100 schedule and pays for the families with eighteen
cut or exceptional interior positions simultaneously. The other conditions
in the seven-fourths criterion retain their original powers. -/

open scoped BigOperators Classical
open Filter Topology
namespace EllipsoidFitting.Roadmap.ProfileEscape
open EllipsoidFitting.Graph Quantitative OriginalEstimatesProof ActualMixedCollision CorePhysical
  HorizontalJoin ShortCollision ProperRecursion
open private calibrated_priced_column_removal_of_extensions from roadmap.critical_first_ordered_columns
open private paid_union_count from roadmap.critical_first_relabeled_columns

/-- Five powers of tree cost pay the square extensions on the entire
unpaid complement, and allow the matching budget to cover r further
addresses as soon as (5+r)κ < 4−p. -/
theorem calibrated_first_root_row_matching_columns (r : ℕ) {ε p : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m c)
    (hr : (5+(r:ℝ))*exponent ε < 4-p) (hκ : 9*exponent ε < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d : ℕ in atTop, let f₀ := retainedWith ε c (witness hε hu).size d
      ∀ (f : DerivationTree →₀ ℝ), f.support ⊆ f₀.support → ∀ T : ℕ,
      firstSelectedExcessCount d f (firstExcessOrbitResidual ε d T ⌊(d:ℝ)^(4-p)⌋₊) ≤
        A*(d:ℝ)^(5*exponent ε)*firstSelectedExcessCircleCount d f (firstMatchingColumnsResidual r ε d T) := by
  have rem := calibrated_priced_column_removal_of_extensions 5
    (fun p => Nonempty (OverlapWickWitness p))
    first_root_pair_extensions_per_deficit (fun _ _ h => (first_unpaid_excess_middle h).1) r
    (fun _ => FirstPaidMatchingColumnRelation r) (fun ts => firstMatchingBudget ts+firstStemMatchingBudget ts)
    (paid_union_count r) hε hu fam hr hκ
  obtain ⟨A,hA,ht⟩ := calibrated_first_excess_root_pair_circle_transfer hε hu fam
  refine ⟨A,hA,?_⟩
  filter_upwards [rem,ht] with d hc ht f₀ f hf T
  apply le_trans _ (ht f hf _ (fun w p hp => (first_unpaid_excess_middle (Finset.sdiff_subset hp)).1))
  unfold firstSelectedExcessCount
  apply Finset.sum_le_sum
  intro w _
  let S := firstUnpaidExcessPatterns ε d T w
  let V := S.filter (fun p => FirstPaidMatchingColumnRelation r p.circle)
  have hV : firstExcessOrbitMass d w (S \ V) + firstExcessOrbitMass d w V = firstExcessOrbitMass d w S :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  exact mul_le_mul_of_nonneg_left ((hc f hf T w le_rfl).trans_eq (sub_eq_of_eq_add hV.symm)) (by positivity)

/-- Exact remaining column allowance and matching cutoff on the 201/100 schedule. -/
theorem first_root_row_excess_powers_at_201_100 :
    4-(201/100:ℝ)-5*exponent (sevenFourthsMomentSlack (201/100)) = 7547/4800 ∧
      (5+(18:ℝ))*exponent (sevenFourthsMomentSlack (201/100)) < 4-(201/100:ℝ) ∧
      9*exponent (sevenFourthsMomentSlack (201/100)) < 1 := by
  norm_num [sevenFourthsMomentSlack,exponent,min_def]

end EllipsoidFitting.Roadmap.ProfileEscape

namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative ProperRecursion ProfileEscape
open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- On the explicit eighteen-address complement it suffices to show a
discounted distinct-column count of order d^(7547/4800). -/
abbrev RootRowMatchingHorizontalEstimates :=
  CappedActivationCircleEstimatesWithRowCost 5 (fun {_} => firstMatchingColumnsResidual 18)
    (3-(201/100:ℝ)) (201/100)

/-- A seven-fourths criterion with full square extension cost paid and a
larger matching sector subtracted on each calibrated sample. -/
theorem seven_fourths_of_root_row_matching_and_native_path
    (circles : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) RootRowMatchingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (path : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (VerticalPolynomial.NativePathPower (1/5))) :
    CriticalWindow (1/4) := by
  have hp : 2 < (201/100:ℝ) := by norm_num
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack (201/100) := by linarith
  have hu : sevenFourthsMomentSlack (201/100) < 1/2 := by linarith
  refine seven_fourths_of_joint_circle_estimates hp ?_ base ?_
  · intro m c fam
    obtain ⟨_,hr,hκ⟩ := first_root_row_excess_powers_at_201_100
    exact first_kernel_of_selected_circles_with_row_cost 5 _ hτ hu
      (calibrated_first_root_row_matching_columns 18 hτ hu fam hr hκ) (circles fam)
  · intro m c fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (path fam)

/-- The full native band on the explicit eighteen-column complement. -/
theorem seven_fourths_of_root_row_matching_and_native_band
    (circles : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) RootRowMatchingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (band : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (VerticalPolynomial.NativeBandPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_root_row_matching_and_native_path circles base
  intro m c fam
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (show 2 < (201/100:ℝ) by norm_num)
  exact VerticalPolynomial.native_path_of_band_power (by linarith only [hlo]) (by linarith only [hhi])
    hhi.le fam (band fam)

/-- On the eighteen-column complement, it suffices to bound the sum of
within-cell second moments of the short native polynomial. -/
theorem seven_fourths_of_root_row_matching_and_short_cells
    (circles : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) RootRowMatchingHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (cells : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (VerticalPolynomial.ShortCellPower (1/5))) :
    CriticalWindow (1/4) := by
  apply seven_fourths_of_root_row_matching_and_native_path circles base
  intro m c fam
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds (show 2 < (201/100:ℝ) by norm_num)
  exact VerticalPolynomial.native_path_of_short_cell_power (by linarith only [hlo]) (by linarith only [hhi])
    hhi.le (by norm_num) fam (cells fam)

end EllipsoidFitting.Roadmap
