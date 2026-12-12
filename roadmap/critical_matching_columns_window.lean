import roadmap.critical_first_joint_window
import roadmap.critical_first_relabeled_columns

/-! # The seven-fourths criterion on the explicit matching complement

At the 201/100 moment schedule, the excess test counts distinct column
relations after removing the paid families with up to thirteen cut or
exceptional interior positions. The other horizontal tests and the native
vertical band at one fifth have the same powers as on the optimized selector.
-/

open Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph Quantitative ProperRecursion ProfileEscape

/-- The first minimum matrix uses exponent 99/100 on both sides. The first
positive-excess count uses exponent 2771/2400 on the explicit complement. -/
abbrev MatchingColumnBandHorizontalEstimates :=
  CappedActivationSelectedCircleEstimatesAt (fun {_} => firstMatchingColumnsResidual 13)
    (3-(201/100:ℝ)) (201/100)

open private sevenFourthsMomentSlack_bounds from roadmap.critical_first_capped_window

/-- The explicit 13-position complement and the native band power imply the
seven-fourths critical window on the 201/100 moment schedule. -/
theorem seven_fourths_of_matching_columns_and_native_band
    (circles : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) MatchingColumnBandHorizontalEstimates)
    (base : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) VerticalPolynomial.TransverseBaseTask)
    (band : OnSevenFourthsMomentFamilies (p:=201/100) (by norm_num) (VerticalPolynomial.NativeBandPower (1/5))) :
    CriticalWindow (1/4) := by
  have hp : 2 < (201/100:ℝ) := by norm_num
  obtain ⟨hlo,hhi,_⟩ := sevenFourthsMomentSlack_bounds hp
  have hτ : 0 < sevenFourthsMomentSlack (201/100) := by linarith
  have hu : sevenFourthsMomentSlack (201/100) < 1/2 := by linarith
  refine seven_fourths_of_joint_circle_estimates hp ?_ base ?_
  · intro m c fam
    obtain ⟨hr,hκ⟩ := first_ordered_excess_powers_at_201_100
    exact first_kernel_of_selected_circles _ hτ hu
      (calibrated_first_matching_columns_residual_circles 13 hτ hu fam hr hκ) (circles fam)
  · intro m c fam
    exact VerticalPolynomial.reference_pairing_of_native_path hτ hu hhi.le (by norm_num) fam
      (VerticalPolynomial.native_path_of_band_power hτ hu hhi.le fam (band fam))

end EllipsoidFitting.Roadmap
