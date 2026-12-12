import roadmap.critical_intermediate_positive_stems
import roadmap.critical_intermediate_leading_receiver
import roadmap.critical_intermediate_creation
import roadmap.critical_intermediate_receiver
import roadmap.critical_intermediate_created_sector
import roadmap.critical_intermediate_row_overlap
import roadmap.critical_intermediate_offdiag
import roadmap.critical_intermediate_jacobi
import roadmap.critical_intermediate_scalar_constant
import roadmap.critical_intermediate_projection
import roadmap.critical_intermediate_trace
import roadmap.critical_intermediate_gram
import roadmap.critical_seven_fourths

/-! # The unit-prefactor window of exponent 31/16

The two fitting-probability limits hold at half-width d^(31/16). At
internal slack 13/30 and degree exponent 1/45, the full inverse correction
has radius o(K^(-3)). The two-sided bound has unit prefactor at every
fixed width exponent strictly above 29/15. -/

open Filter Topology Asymptotics MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin RemainingScaffold
  OriginalEstimatesProof Quantitative.polynomialWitness

/-- A vertical test on the two calibrated families at degree exponent 1/45. -/
abbrev OnThirtyOneSixteenthsFamilies :=
  OnWindowFamiliesAt (τ := 13/30) (by norm_num) (by norm_num)

/-- A vertical estimate at the lower calibrated sample gives the primal certificate. -/
theorem intermediate_primal_of_vertical
    (vertical : let P := witness (ε := 13/30) (by norm_num) (by norm_num)
      Nonempty (VerticalEstimate (13/30) P.sampleMinus P.primalCoefficients P.size)) :
    let P := witness (ε := 13/30) (by norm_num) (by norm_num)
    Nonempty (ConstructionControl 0 P.sampleMinus P.degree P.size P.aspectMinus
      P.primalCoefficients (inverseDegreeCube P.degree) (edgeMargin (13/30))) := by
  let τ := (13/30 : ℝ)
  have hτ : 0 < τ := by norm_num [τ]
  have hu : τ < 1/2 := by norm_num [τ]
  let P := witness hτ hu
  have fam : IsCalibratedHorizontalFamily hτ hu P.sampleMinus P.primalCoefficients := Or.inl ⟨rfl,rfl⟩
  apply primal_construction_of_controls_at_degree hτ hu (by norm_num [τ,exponent]) _ vertical
  exact ProfileEscape.calibrated_horizontal_of_level_rate hτ hu
    (by norm_num [τ,exponent]) (by norm_num [τ,exponent]) fam

/-- A vertical estimate at the upper calibrated sample gives asymptotic refutation. -/
theorem intermediate_refutation_of_vertical
    (vertical : let P := witness (ε := 13/30) (by norm_num) (by norm_num)
      Nonempty (VerticalEstimate (13/30) P.samplePlus P.dualCoefficients P.size)) :
    Tendsto (fun d => fitProb d ((witness (ε := 13/30) (by norm_num) (by norm_num)).samplePlus d))
      atTop (𝓝 0) := by
  let τ := (13/30 : ℝ)
  have hτ : 0 < τ := by norm_num [τ]
  have hu : τ < 1/2 := by norm_num [τ]
  let P := witness hτ hu
  have fam : IsCalibratedHorizontalFamily hτ hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  apply dual_refutation_of_control_and_energies_at_slack hτ hu _ intermediate_dual_empirical_energies
  apply dual_construction_of_controls_at_degree hτ hu (by norm_num [τ,exponent]) _ vertical
  exact ProfileEscape.calibrated_horizontal_of_level_rate hτ hu
    (by norm_num [τ,exponent]) (by norm_num [τ,exponent]) fam

/-- The internal half-width has exponent 29/15. Its constant fits in the
power gap 31/16 - 29/15 = 1/240. -/
theorem thirty_one_sixteenths_of_vertical
    (vertical : OnThirtyOneSixteenthsFamilies (fun ε m c S => Nonempty (VerticalEstimate ε m c S))) :
    CriticalWindow (7/16) := by
  apply criticalWindow_of_fixed_certificates (τ := 13/30) (by norm_num) (by norm_num) (by norm_num)
  · exact intermediate_primal_of_vertical (vertical (Or.inl ⟨rfl,rfl⟩))
  · exact intermediate_refutation_of_vertical (vertical (Or.inr ⟨rfl,rfl⟩))

/-- A saving on the positive stems of the two old boundary roots suffices
throughout the calibrated degree range below one forty-fifth. The radius
must beat the inverse cube of the selected degree. -/
theorem criticalWindow_of_positive_stems_at {ε τ a : ℝ}
    (hτ : 0 < τ) (hu : τ < 1/2) (hgap : τ < ε)
    (hlower : 1 ≤ 300*exponent τ) (hupper : exponent τ ≤ 1/45) (ha : 1/2-τ < a)
    (stems : OnWindowFamiliesAt hτ hu (VerticalPolynomial.PositiveStemBound a)) :
    CriticalWindow ε := by
  let P := witness hτ hu
  have horiz {m c} (f : IsCalibratedHorizontalFamily hτ hu m c) :=
    ProfileEscape.calibrated_horizontal_of_level_rate hτ hu (by linarith only [hlower]) (by linarith only [hupper]) f
  have vert {m c} (f : IsCalibratedHorizontalFamily hτ hu m c) :=
    VerticalPolynomial.vertical_of_leading_receiver hτ hu hupper f
      (VerticalPolynomial.leading_receiver_of_positive_stems hτ hu hupper ha f (stems f))
  have lower : IsCalibratedHorizontalFamily hτ hu P.sampleMinus P.primalCoefficients := Or.inl ⟨rfl,rfl⟩
  have upper : IsCalibratedHorizontalFamily hτ hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  apply criticalWindow_of_fixed_certificates hτ hu hgap
  · exact primal_construction_of_controls_at_degree hτ hu hlower (horiz lower) (vert lower)
  apply dual_refutation_of_control_and_energies_at_slack hτ hu
    (dual_construction_of_controls_at_degree hτ hu hlower (horiz upper) (vert upper))
  apply dual_empirical_energies_of_collision_power (q := 1/5) (b := 1/10) hτ hu
    (by unfold exponent at hupper;linarith) (by norm_num)
  refine ⟨fun _ => Set.univ,fun _ => MeasurableSet.univ,?_,?_⟩
  · simp [GaussianSampleGood]
  · simpa only [Measure.restrict_univ] using
      ProfileEscape.calibrated_collision_energy_below_one_fortieth hτ hu
        (by linarith only [hupper]) (by linarith only [hlower]) upper

/-- Every fixed half-width exponent strictly above 29/15 has prefactor one.
At degree exponent 1/45, the positive stems have mean square O(d^(-61/440)).
Their simultaneous radius d^(-3/44) beats the inverse-cube budget d^(-1/15). -/
theorem criticalWindow_above_twenty_nine_fifteenths {ε : ℝ} (hε : 13/30 < ε) :
    CriticalWindow ε := by
  apply criticalWindow_of_positive_stems_at (τ := 13/30) (a := 3/44)
    (by norm_num) (by norm_num) hε (by norm_num [exponent])
    (by norm_num [exponent]) (by norm_num)
  intro m c fam
  obtain ⟨C,hC,hE⟩ := VerticalPolynomial.calibrated_positive_stem_energy
    (by norm_num) (by norm_num) (by norm_num [exponent]) fam
  exact VerticalPolynomial.positive_stems_of_energy (by norm_num : 2*(3/44:ℝ) < 61/440) hC hE

/-- Both fitting-probability limits at half-width d^(31/16), with prefactor one. -/
theorem thirty_one_sixteenths : CriticalWindow (7/16) :=
  criticalWindow_above_twenty_nine_fifteenths (by norm_num)

/-- A bound on the restored-column constraint alone gives the two-sided 31/16 window. -/
theorem thirty_one_sixteenths_of_restored_constraint
    (restored : OnThirtyOneSixteenthsFamilies VerticalPolynomial.IntermediateRestoredConstraint) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_of_intermediate_restored_constraint (by norm_num) (by norm_num)
    (by norm_num [exponent]) fam (restored fam)

/-- The centered collision and the low-cost signed creation field already have
the required operator radius. Only the signed sum of the large-word creation
field and the full restored-column constraint remains in this formulation. -/
theorem thirty_one_sixteenths_of_restored_large_creation
    (large : OnThirtyOneSixteenthsFamilies VerticalPolynomial.RestoredLargeCreationTask) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  have hκ : exponent (13/30) ≤ 1/45 := by norm_num [exponent]
  exact VerticalPolynomial.vertical_of_centered_and_large_creation (by norm_num) (by norm_num) hκ fam
    (VerticalPolynomial.intermediate_centered_collision_good (by norm_num) (by norm_num) hκ fam) (large fam)

/-- The finite, normal, double-collision and single-coordinate responses are
within the error budget. Bounding the remaining kernel matrix suffices. -/
theorem thirty_one_sixteenths_of_kernel
    (kernel : OnThirtyOneSixteenthsFamilies VerticalPolynomial.IntermediateKernelTask) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_of_intermediate_kernel (by norm_num) (by norm_num)
    (by norm_num [exponent]) fam (kernel fam)

/-- The fourth-trace approach needs two types of row overlaps, on the
diagonal and off it, of the short coupled comparison polynomial. -/
theorem thirty_one_sixteenths_of_short_row_overlaps
    (rows : OnThirtyOneSixteenthsFamilies VerticalPolynomial.ShortRowOverlapTest) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_of_short_row_overlap (by norm_num) (by norm_num)
    (by norm_num) fam (rows fam)

/-- A single comparison of the short native stem sum with the full-sample
projection suffices on each side. The matrix norm has the inverse-cube budget. -/
theorem thirty_one_sixteenths_of_short_comparison
    (short : OnThirtyOneSixteenthsFamilies VerticalPolynomial.ShortNativeComparisonTask) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_of_short_native_comparison (by norm_num) (by norm_num)
    (by norm_num) fam (short fam)

/-- Both tests in the short comparison can be evaluated as polynomials of the
original Gaussian sample. The fitted projection is eliminated by clearing the
rank-one denominator. -/
theorem thirty_one_sixteenths_of_short_polynomial
    (short : OnThirtyOneSixteenthsFamilies VerticalPolynomial.ShortPolynomialComparisonTask) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_of_short_polynomial_comparison (by norm_num) (by norm_num)
    (by norm_num) fam (short fam)

/-- It suffices to bound one clipped fourth trace of the full signed polynomial
on each sample. The clipping scale is d^(-3/10). -/
theorem thirty_one_sixteenths_of_clipped_fourth
    (fourth : OnThirtyOneSixteenthsFamilies VerticalPolynomial.IntermediateClippedFourth) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  exact VerticalPolynomial.vertical_estimate_of_intermediate_fourth fam (fourth fam)

/-- Backward Jacobi summation and the off-diagonal normal equations give the
full signed scalar estimate, including the fitted identity projection. -/
theorem intermediate_reference_pairing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hκ : exponent ε ≤ 1/45) {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m c) :
    VerticalPolynomial.ReferencePairingPower (17/40) ε m c (witness hε hu).size := by
  apply VerticalPolynomial.reference_pairing_of_offdiag_score hε hu (by norm_num) fam (A:=210000) (by norm_num)
  exact VerticalPolynomial.calibrated_short_offdiag_inverse hε hu hκ fam

/-- Only the transverse quadratic-form estimate is needed on the two calibrated
samples for the two-sided unit-prefactor window of exponent 31/16. -/
theorem thirty_one_sixteenths_of_transverse
    (base : OnThirtyOneSixteenthsFamilies VerticalPolynomial.TransverseBaseTask) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  apply VerticalPolynomial.vertical_of_tasks_at_power_all_slacks (by norm_num) (by norm_num)
    (β := 17/40) (by norm_num) (by norm_num) fam (base fam)
  exact intermediate_reference_pairing (by norm_num) (by norm_num)
    (by norm_num [exponent]) fam

/-- Separate transverse and scalar tests at this exponent. Both cutoffs in
the signed scalar are the ceiling of (log d)/3. -/
theorem thirty_one_sixteenths_of_transverse_and_short_scalar
    (base : OnThirtyOneSixteenthsFamilies VerticalPolynomial.TransverseBaseTask)
    (scalar : OnThirtyOneSixteenthsFamilies VerticalPolynomial.ThirdLogScalarPower) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_vertical
  intro m c fam
  apply VerticalPolynomial.vertical_of_tasks_at_power_all_slacks (by norm_num) (by norm_num)
    (β := 2/5) (by norm_num) (by norm_num) fam (base fam)
  exact VerticalPolynomial.reference_pairing_of_third_log_scalar (by norm_num) (by norm_num)
    fam (scalar fam)

theorem thirty_one_sixteenths_of_transverse_and_short_second_moment
    (base : OnThirtyOneSixteenthsFamilies VerticalPolynomial.TransverseBaseTask)
    (moment : OnThirtyOneSixteenthsFamilies VerticalPolynomial.ThirdLogSecondMoment) :
    CriticalWindow (7/16) := by
  apply thirty_one_sixteenths_of_transverse_and_short_scalar base
  intro m c fam
  exact VerticalPolynomial.third_log_scalar_power_of_second_moment (moment fam)

end EllipsoidFitting.Roadmap
